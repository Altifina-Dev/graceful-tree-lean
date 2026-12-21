import Cut.Invariant

/-! The two elementary extremal families in Sections 1 and 17. -/

namespace Cut
open G57

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Check the differences without changing the proposed labeling. -/
theorem realizes_of_differences (ht : G.IsTree) (f : Label V)
    (hd : ∀ x y u v, G.Adj x y → G.Adj u v →
      (((f x).val : ℤ) - (f y).val).natAbs = (((f u).val : ℤ) - (f v).val).natAbs →
      s(x,y) = s(u,v)) : Realizes G f := by
  apply (realizes_iff G ht f).mpr
  intro e e' he
  apply lengthIndex_injective f f.injective hd
  apply Fin.ext
  exact congrArg (· - 1) he

theorem star (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) (c : V)
    (hs : ∀ x y, G.Adj x y → x = c ∨ y = c) : Alpha G := by
  classical
  let p := Fintype.equivFin V
  let z : Fin (Fintype.card V) := ⟨0, by omega⟩
  let f := p.trans (Equiv.swap (p c) z)
  have hc : (f c).val = 0 := by simp [f,z]
  refine ⟨f,0,realizes_of_differences ht f ?_,hn,?_⟩
  · intro x y u v hxy huv he
    simp only [Sym2.eq_iff, ← f.injective.eq_iff, Fin.ext_iff]
    rcases hs x y hxy with hx | hy <;> rcases hs u v huv with hu | hv <;>
      subst_vars <;> omega
  · intro x y he h
    apply he.ne
    apply f.injective
    apply Fin.ext
    rcases hs x y he with hx | hy <;> subst_vars <;> omega

theorem path (ht : G.IsTree) {n : ℕ} (hn : 2 ≤ n) (p : V ≃ Fin n)
    (ha : ∀ x y, G.Adj x y →
      (p x).val + 1 = (p y).val ∨ (p y).val + 1 = (p x).val) : Alpha G := by
  have hc : n = Fintype.card V := by simpa using Fintype.card_congr p.symm
  subst n
  let z : Equiv.Perm (Fin (Fintype.card V)) :=
    Equiv.ofBijective zigzag (Finite.injective_iff_bijective.mp zigzag_injective)
  refine ⟨p.trans z, (Fintype.card V - 1) / 2, realizes_of_differences ht _ ?_, by omega, ?_⟩
  · intro x y u v hxy huv he
    have hx := ha x y hxy
    have hu := ha u v huv
    change (((zigzag (p x)).val : ℤ) - (zigzag (p y)).val).natAbs =
      (((zigzag (p u)).val : ℤ) - (zigzag (p v)).val).natAbs at he
    rw [zigzag_length hx, zigzag_length hu] at he
    simp only [Sym2.eq_iff, ← p.injective.eq_iff, Fin.ext_iff]
    omega
  · intro x y hxy
    have hx := ha x y hxy
    change ¬ ((zigzag (p x)).val ≤ _ ↔ (zigzag (p y)).val ≤ _)
    simp only [zigzag]
    split_ifs <;> omega

end Cut

#print axioms Cut.star
#print axioms Cut.path
