import Cut.MixSupplyBranches

/-!
Bounded graph distance, allowing pauses. These finite balls will
serve both to bound losses and to separate the selected pieces.
-/

namespace Cut.MixSupply.Tree
open G57 Finset
open scoped Classical

variable (T : Tree)

inductive Reach : ℕ → T.V → T.V → Prop where
  | start (x : T.V) : Reach 0 x x
  | step {x y z : T.V} {r : ℕ} (p : Reach r x y) (edge : y = z ∨ T.G.Adj y z) :
      Reach (r+1) x z

noncomputable def ball (r : ℕ) (x : T.V) := univ.filter (T.Reach r x)

noncomputable def grow (s : Finset T.V) := s ∪ s.biUnion (fun x => T.G.neighborFinset x)

def Clear (H : Finset T.V) (D r : ℕ) (x : T.V) :=
  ∀ y, T.Reach r x y → y ∉ H ∧ T.G.degree y ≤ D

variable {T} {x y z : T.V} {H : Finset T.V} {r t D : ℕ}

theorem Reach.extend (a : T.Reach r x y) (b : r ≤ t) : T.Reach t x y := by
  induction b with
  | refl => exact a
  | step _ ih => exact ih.step (.inl rfl)

theorem Reach.append (a : T.Reach r x y) (b : T.Reach t y z) : T.Reach (r+t) x z := by
  induction b with
  | start => exact a
  | step _ e ih => exact (ih a).step e

theorem Reach.flip (a : T.Reach r x y) : T.Reach r y x := by
  induction a with
  | start => exact .start _
  | @step u v w n _ e ih =>
    rw [Nat.add_comm n 1]
    exact ((Reach.start w).step (e.imp Eq.symm SimpleGraph.Adj.symm)).append ih

theorem Reach.one (e : T.G.Adj x y) : T.Reach 1 x y :=
  (Reach.start x).step (.inr e)

theorem Reach.self (T : Tree) (r : ℕ) (x : T.V) : T.Reach r x x :=
  (Reach.start x).extend (Nat.zero_le _)

theorem mem_ball : y ∈ T.ball r x ↔ T.Reach r x y := by simp [ball]

theorem Clear.here (a : T.Clear H D r x) : x ∉ H ∧ T.G.degree x ≤ D :=
  a x (.self T r x)

theorem Clear.near (a : T.Clear H D r x) (p : T.Reach t x y) {k : ℕ}
    (le : t+k ≤ r) : T.Clear H D k y :=
  fun _ q => a _ ((p.append q).extend le)

theorem mem_grow {s : Finset T.V} :
    x ∈ T.grow s ↔ x ∈ s ∨ ∃ y ∈ s, T.G.Adj y x := by simp [grow]

theorem grow_size (T : Tree) (s : Finset T.V) :
    (T.grow s).card ≤ s.card + T.mass s := by
  refine (card_union_le _ _).trans (Nat.add_le_add le_rfl (card_biUnion_le.trans ?_))
  simp only [SimpleGraph.card_neighborFinset_eq_degree,mass,le_refl]

theorem ball_bound (a : T.Clear H D r x) : (T.ball r x).card ≤ (D+1)^r := by
  induction r with
  | zero =>
    rw [pow_zero]
    have eq (z : T.V) (h : z ∈ T.ball 0 x) : z = x := by
      cases mem_ball.mp h
      rfl
    exact card_le_one.mpr (fun _ p _ q => (eq _ p).trans (eq _ q).symm)
  | succ r ih =>
    have old : T.Clear H D r x := fun v h => a v (h.extend (by omega))
    have sub : T.ball (r+1) x ⊆ T.grow (T.ball r x) := by
      intro v hv
      apply mem_grow.mpr
      cases mem_ball.mp hv with
      | step p e =>
        rcases e with rfl|e
        · exact .inl (mem_ball.mpr p)
        exact .inr ⟨_,mem_ball.mpr p,e⟩
    apply (card_le_card sub).trans
    apply (T.grow_size _).trans
    have le := T.mass_bound (T.ball r x) D (fun v h => (old v (mem_ball.mp h)).2)
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ (ih old))
    rw [Nat.mul_add,Nat.mul_one]
    omega

#print axioms ball_bound

end Cut.MixSupply.Tree
