import Cut.DictChoice

/-!
Select a bounded library for each designation. Charge each row to its
resources outside the prescribed set. Before the next designation is
processed, remove every resource that has reached the bound.
-/

namespace Cut.Dict
open Finset

/-- A seed specifies one complete candidate. The target is the part of
the row fixed by the designation, for instance the two labels of a
path anchor. -/
structure Data (A S R : Type*) where
  tags : Finset A
  seeds : A → Finset S
  target : A → Finset R
  row : A → S → Finset R

variable {A S R : Type*} [DecidableEq R]

def Data.extra (P : Data A S R) (a : A) (s : S) := P.row a s \ P.target a

def degree (I : Finset A) (D : A → Finset S) (row : A → S → Finset R) (x : R) :=
  ∑ a ∈ I, load (D a) (row a) x

theorem degree_total {I : Finset A} {D : A → Finset S} {row : A → S → Finset R} {L b : ℕ}
    (size : ∀ a ∈ I, (D a).card = L) (width : ∀ a ∈ I, ∀ t ∈ D a, (row a t).card ≤ b)
    (F : Finset R) : ∑ x ∈ F, degree I D row x ≤ I.card*(L*b) := by
  unfold degree
  rw [sum_comm]
  calc
    _ ≤ ∑ _a ∈ I, L*b := by
      refine sum_le_sum (fun a ha => ?_)
      have ht := load_total (width a ha) F
      rwa [size a ha] at ht
    _ = _ := by simp

/-- A bound on the number of saturated resources valid for arbitrary
types. Only resources appearing in already chosen rows are needed. -/
theorem saturated {I : Finset A} {D : A → Finset S} {row : A → S → Finset R} {L b B F : ℕ}
    (size : ∀ a ∈ I, (D a).card = L) (width : ∀ a ∈ I, ∀ t ∈ D a, (row a t).card ≤ b)
    (pos : 0 < B) (budget : I.card*(L*b) ≤ F*B) :
    ∃ T : Finset R, T.card ≤ F ∧ ∀ x, B ≤ degree I D row x → x ∈ T := by
  let U := I.biUnion (fun a => (D a).biUnion (row a))
  let T := U.filter (fun x => B ≤ degree I D row x)
  have he : T.card*B ≤ F*B := calc
    _ = ∑ _x ∈ T, B := by simp
    _ ≤ ∑ x ∈ T, degree I D row x := sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ I.card*(L*b) := degree_total size width T
    _ ≤ _ := budget
  refine ⟨T,Nat.le_of_mul_le_mul_right he pos,?_⟩
  intro x hx
  refine mem_filter.mpr ⟨?_,hx⟩
  by_contra hn
  have hz : degree I D row x = 0 := by
    refine sum_eq_zero (fun a ha => load_zero.mpr ?_)
    exact fun s hs h => hn (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨s,hs,h⟩⟩)
  omega

/-- Candidate size, incidence and room for L choices at each tag.
Here B bounds uses away from the target and F bounds the number of
saturated resources at any step. -/
structure Supply (P : Data A S R) (L b C B F : ℕ) : Prop where
  width : ∀ a ∈ P.tags, ∀ t ∈ P.seeds a, (P.row a t).card ≤ b
  covers : ∀ a ∈ P.tags, ∀ t ∈ P.seeds a, P.target a ⊆ P.row a t
  hit : ∀ a ∈ P.tags, ∀ x, load (P.seeds a) (P.extra a) x ≤ C
  room : ∀ a ∈ P.tags, (F+L*b)*C+L ≤ (P.seeds a).card
  pos : 0 < B
  budget : P.tags.card*(L*b) ≤ F*B

/-- The selected dictionary. The off-target load is at most one at
each designation and at most B across them all. -/
structure Library (P : Data A S R) (L b B : ℕ) (D : A → Finset S) : Prop where
  sub : ∀ a ∈ P.tags, D a ⊆ P.seeds a
  size : ∀ a ∈ P.tags, (D a).card = L
  width : ∀ a ∈ P.tags, ∀ t ∈ D a, (P.row a t).card ≤ b
  covers : ∀ a ∈ P.tags, ∀ t ∈ D a, P.target a ⊆ P.row a t
  one : ∀ a ∈ P.tags, ∀ x, load (D a) (P.extra a) x ≤ 1
  cap : ∀ x, degree P.tags D P.extra x ≤ B

variable [DecidableEq A] [DecidableEq S] {P : Data A S R} {L b C B F : ℕ}

omit [DecidableEq S] in
private theorem degree_insert {I : Finset A} {a : A} (ha : a ∉ I) (D : A → Finset S)
    (T : Finset S) (row : A → S → Finset R) (x : R) :
    degree (insert a I) (Function.update D a T) row x =
      load T (row a) x + degree I D row x := by
  unfold degree
  rw [sum_insert ha,Function.update_self]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction)]

private theorem grow (h : Supply P L b C B F) (I : Finset A) (sub : I ⊆ P.tags) :
    ∃ D : A → Finset S, (∀ a ∈ I, D a ⊆ P.seeds a) ∧ (∀ a ∈ I, (D a).card = L) ∧
      (∀ a ∈ I, ∀ x, load (D a) (P.extra a) x ≤ 1) ∧ ∀ x, degree I D P.extra x ≤ B := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp [degree]⟩
  | @insert a I ha ih =>
    have s := insert_subset_iff.mp sub
    obtain ⟨D,pd,sz,one,cap⟩ := ih s.2
    have width (i : A) (hi : i ∈ insert a I) (t : S) (ht : t ∈ P.seeds i) :
        (P.extra i t).card ≤ b :=
      (card_le_card sdiff_subset).trans (h.width i (sub hi) t ht)
    obtain ⟨T,small,full⟩ := saturated sz
      (fun i hi t ht => width i (mem_insert_of_mem hi) t (pd i hi ht))
      h.pos ((Nat.mul_le_mul_right _ (card_le_card s.2)).trans h.budget)
    have room := Nat.add_le_add_right
      (Nat.mul_le_mul_right C (Nat.add_le_add_right small (L*b))) L
    obtain ⟨Y,py,ny,clear,dy⟩ := choose_many (width a (mem_insert_self ..)) (h.hit a s.1) T
      (room.trans (h.room a s.1))
    refine ⟨Function.update D a Y,?_,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction)]
      exact pd i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction)]
      exact sz i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction)]
      exact one i hi
    · intro x
      rw [degree_insert ha]
      by_cases hx : B ≤ degree I D P.extra x
      · have hz : load Y (P.extra a) x = 0 := load_zero.mpr (fun t ht hit =>
          disjoint_left.mp (clear t ht) hit (full x hx))
        rw [hz,zero_add]
        exact cap x
      · have := dy x
        omega

theorem Supply.build (h : Supply P L b C B F) :
    ∃ D : A → Finset S, Library P L b B D := by
  obtain ⟨D,pd,sz,one,cap⟩ := grow h P.tags (Subset.rfl)
  exact ⟨D,pd,sz,fun i hi s hs => h.width i hi s (pd i hi hs),
    fun i hi s hs => h.covers i hi s (pd i hi hs),one,cap⟩

#print axioms Supply.build

end Cut.Dict
