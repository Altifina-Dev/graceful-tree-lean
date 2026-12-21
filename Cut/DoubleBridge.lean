import Cut.DoubleShift

/-!
For nonadjacent parents the reduction uses an edge e,z away from
them. The parameter w equals v if no intermediate vertex is removed.
Otherwise w has exactly the two neighbors u and v.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

variable {A : Rooting V} {r : V → V} {g : V → ℕ}

structure Bridge (A : Rooting V) (a : V → Prop) (u v e z w : V) : Prop where
  root : A.root = v
  uv : u ≠ v
  uw : u ≠ w
  ue : A.graph.Adj u e
  ez : A.graph.Adj e z
  ev : e ≠ v
  ew : e ≠ w
  zu : z ≠ u
  zv : z ≠ v
  zw : z ≠ w
  direct : w = v → A.parent u = e
  between : w ≠ v → A.parent u = w ∧ A.parent w = v ∧
    (∀ x, A.graph.Adj w x → x = u ∨ x = v) ∧ ¬a w

namespace Bridge

variable (b : Bridge A a u₀ v e z w)
include b

omit [Fintype V] in
theorem pair :
    ∃ k, (k = e ∨ k = z) ∧ (∀ x, x = e ∨ x = z → k = x ∨ A.depth k < A.depth x) := by
  rcases (A.adj_iff.mp b.ez).2 with h | h
  · have f := A.fall e (A.ne_root b.ez.ne h)
    rw [h] at f
    refine ⟨z,.inr rfl,?_⟩
    rintro x (rfl | rfl)
    · exact .inr f
    · exact .inl rfl
  · have f := A.fall z (A.ne_root b.ez.ne.symm h)
    rw [h] at f
    refine ⟨e,.inl rfl,?_⟩
    rintro x (rfl | rfl)
    · exact .inl rfl
    · exact .inr f

omit [Fintype V] in
theorem no_parent (x : V) (hx : x ≠ u₀) (mid : w ≠ v) : A.parent x ≠ w := by
  intro eq
  have nv : x ≠ v := by
    intro he
    rw [he,← b.root,A.fixed,b.root] at eq
    exact mid eq.symm
  have h := A.adj_parent (x := x) (nv ∘ fun h => h.trans b.root)
  rw [eq] at h
  exact nv (((b.between mid).2.2.1 x h.symm).resolve_left hx)

theorem contract (one : Root.Principle.{u}) (size : Root.Λ*Fintype.card V ≤ D) :
    ∃ (r : V → V) (f : V → ℕ), Small A r D f ∧
      f u₀ = 0 ∧ f v = 0 ∧ f w = 0 ∧ f e = f z ∧ 0 < f e ∧
      (∀ x y, x ≠ v → x ≠ e → x ≠ w → y ≠ v → y ≠ e → y ≠ w → f x = f y → x = y) ∧
      (∀ x, r x = x → x ≠ A.root → x ≠ u₀ ∧ x ≠ w) := by
  classical
  obtain ⟨k,hk,hdepth⟩ := b.pair
  have ke : k ≠ u₀ := by rcases hk with rfl|rfl; exact b.ue.ne.symm; exact b.zu
  have kw : k ≠ w := by rcases hk with rfl|rfl; exact b.ew; exact b.zw
  have kv : k ≠ v := by rcases hk with rfl|rfl; exact b.ev; exact b.zv
  let r (x : V) := if x = u₀ ∨ x = w then v else if x = e ∨ x = z then k else x
  have rv : r v = v := by simp [r,b.uv.symm,b.ev.symm,b.zv.symm]
  have ru : r u₀ = v := by simp [r]
  have rw' : r w = v := by simp [r]
  have re : r e = k := by simp [r,b.ue.ne.symm,b.ew]
  have rz : r z = k := by simp [r,b.zu,b.zw]
  have rk : r k = k := by simp [r,ke,kw]
  have cases' (x : V) : r x = v ∨ r x = k ∨ r x = x := by unfold r; split_ifs <;> simp
  have h : Collapse A r := by
    refine ⟨by rw [b.root,rv],?_,?_⟩
    · intro x
      rcases cases' x with h|h|h
      · rw [h,rv]
      · rw [h,rk]
      · rw [h]; exact h
    · intro x
      unfold r
      split
      · exact .inl b.root.symm
      split
      · rename_i h
        exact .inr (hdepth x h)
      · exact .inr (.inl rfl)
  obtain ⟨f,sm⟩ := reduce one h size
  refine ⟨r,f,sm,(sm.zero h).mpr (ru.trans b.root.symm),b.root ▸ sm.root,
    (sm.zero h).mpr (rw'.trans b.root.symm),(sm.fiber _ _).mpr (re.trans rz.symm),?_,?_,?_⟩
  · apply Nat.pos_of_ne_zero
    rw [ne_eq,sm.zero h,re,b.root]
    exact kv
  · intro x y xv xe xw yv ye yw he
    rw [sm.fiber] at he
    unfold r at he
    have := b.uv
    have := b.zu
    have := b.zv
    have := b.ue.ne
    split_ifs at he <;> grind
  · intro x fixed ne
    constructor
    · rintro rfl
      exact b.uv (fixed.symm.trans ru)
    · rintro rfl
      exact ne ((fixed.symm.trans rw').trans b.root.symm)

#print axioms contract

end Bridge
end Cut.Double
