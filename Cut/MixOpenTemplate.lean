import Cut.MixOpenPathRegular
import Cut.MixWeightPlan

/-!
Input to the regular placement. The window indices are finite,
and each exchange role will use the same number of vertices.
The two disjoint pools contain enough candidates for any of the
four role requests, even when three requests use the same pool.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

def meets {T : Tree} (F : Board T) (x : T.V) (a : ℤ) :=
  ∃ y ∈ F.P, T.G.Adj x y ∧ F.p y = a

def load {T : Tree} (F : Board T) {w : ℕ} (u : Fin w → T.V) (a : ℤ) :=
  univ.filter (fun i => meets F (u i) a)

def Limited {T : Tree} (F : Board T) {w : ℕ} (u : Fin w → T.V) (n : ℕ) :=
  (∀ i, meets F (u i) 0) ∨ ∀ a, (load F u a).card ≤ n

structure Template {T : Tree} (F : Board T) (m : Finset T.V) (path : Bool) (w D n : ℕ)
    (u : Fin w → Pos path → T.V) : Prop where
  mobile : ∀ i j, u i j ∈ m
  inj : ∀ {i j k l}, u i j = u k l → i = k ∧ j = l
  chain : ∀ i j k l, T.G.Adj (u i j) (u k l) ↔ i = k ∧ beside j.val l.val
  parent : path = false → ∀ i j, j.val = 1 → T.R.parent (u i j) =
    u i (MixWeight.Reserve.first path)
  inside : ∀ i j, ¬ retained j → ∀ y, T.G.Adj (u i j) y → ∃ k, y = u i k
  degree : ∀ i j, T.G.degree (u i j) ≤ D
  clear : path = true → ∀ i j, ∀ y ∈ F.P, ¬ T.G.Adj (u i j) y
  limited : Limited F (fun i => u i (MixWeight.Reserve.first path)) n

def typeA : Case → ℕ × Bool
  | .forest d => (d,false)
  | .copy d => (d,true)
  | .path => (2,false)

def typeB : Case → ℕ × Bool
  | .forest _ => (1,false)
  | .copy _ => (1,false)
  | .path => (0,true)

def useA : Case → Role → Bool
  | .forest _, i => !i.2
  | .copy _, i => i.1 && !i.2
  | .path, i => i.1 == i.2

structure Candidate {T : Tree} (F : Board T) (m : Finset T.V)
    (kind : ℕ × Bool) (x : T.V) : Prop where
  mem : x ∈ m
  adjacent : ∀ y, T.G.Adj x y → y ∈ m ∨ y ∈ F.P
  degree : T.G.degree x = kind.1 + kind.2.toNat
  contact : (∃ y ∈ F.P, T.G.Adj x y) ↔ kind.2 = true

structure Candidates {T : Tree} (F : Board T) (m : Finset T.V) (c : Case)
    {w : ℕ} {path : Bool} (u : Fin w → Pos path → T.V) (A B : Finset T.V) : Prop where
  first : ∀ x ∈ A, Candidate F m (typeA c) x
  second : ∀ x ∈ B, Candidate F m (typeB c) x
  dis : Disjoint A B
  independent : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ¬ T.G.Adj x y
  clear : ∀ x ∈ A ∪ B, ∀ i j, x ≠ u i j ∧ ¬ T.G.Adj x (u i j)

def roleType (c : Case) (i : Role) :=
  if useA c i then typeA c else typeB c

structure Trades {T : Tree} (F : Board T) (m : Finset T.V) (c : Case)
    {w : ℕ} {path : Bool} (u : Fin w → Pos path → T.V) (k : ℕ)
    (v : Role × Fin k → T.V) : Prop where
  inj : Function.Injective v
  valid : ∀ i, Candidate F m (roleType c i.1) (v i)
  independent : ∀ i j, ¬ T.G.Adj (v i) (v j)
  clear : ∀ h i j, v h ≠ u i j ∧ ¬ T.G.Adj (v h) (u i j)

theorem role_eq (p : MixWeight.Scheme) (i : Role) :
    roleType p.T i = ((p.deal i.1).degree i.2,(p.deal i.1).touches i.2) := by
  unfold MixWeight.Scheme.deal
  rcases i with ⟨_|_,_|_⟩ <;> cases p.T <;> rfl

theorem role_free (c : Case) : (roleType c (false,false)).2 = false := by cases c <;> rfl

theorem take_indices {V I : Type*} [Fintype I] {F : Finset V}
    (a : Fintype.card I ≤ F.card) : ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ F := by
  rw [← Fintype.card_coe] at a
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le a
  exact ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),fun i => (e i).property⟩

theorem Candidates.trades {T : Tree} {F : Board T} {m A B : Finset T.V}
    {c : Case} {w k : ℕ} {path : Bool} {u : Fin w → Pos path → T.V}
    (h : Candidates F m c u A B) (p : 4*k ≤ A.card) (q : 4*k ≤ B.card) :
    ∃ v, Trades F m c u k v := by
  have count : Fintype.card (Role × Fin k) = 4*k := by
    simp [Fintype.card_prod,MixWeight.Role]
  obtain ⟨a,inj,ma⟩ := take_indices (count.le.trans p)
  obtain ⟨b,inj',mb⟩ := take_indices (count.le.trans q)
  let v (i : Role × Fin k) := if useA c i.1 then a i else b i
  have inside (i) : v i ∈ A ∪ B := by
    unfold v
    split
    · exact mem_union_left _ (ma _)
    exact mem_union_right _ (mb _)
  have different (i j) : a i ≠ b j := fun eq => disjoint_left.mp h.dis (ma i) (eq.symm ▸ mb j)
  refine ⟨v,?_,?_,fun i j => h.independent _ (inside i) _ (inside j),
    fun i => h.clear _ (inside i)⟩
  · intro i j e
    unfold v at e
    split at e <;> split at e
    · exact inj e
    · exact (different _ _ e).elim
    · exact (different _ _ e.symm).elim
    exact inj' e
  intro i
  unfold v roleType
  split
  · exact h.first _ (ma _)
  exact h.second _ (mb _)

#print axioms Candidates.trades

end
end Cut.MixOpen
