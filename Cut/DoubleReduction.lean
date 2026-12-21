import Cut.DoubleRecovery

/-!
Project the parent map to the retained vertices, keeping the root.
A removed vertex can project to the root or to a shallower vertex.
The old labels are pulled back to the original vertex set.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

variable {A : Rooting V}

omit [Fintype V] in
theorem Paid.change (eq : A.graph = R.graph) (h : Paid A f D P t) : Paid R f D P t := by
  unfold Paid Hit at *
  rwa [eq] at h

omit [Fintype V] in
theorem back (h : A.parent x = y) (ne : x ≠ y) : A.parent y ≠ x := by
  intro g
  have a := A.fall _ (A.ne_root ne h)
  have b := A.fall _ (A.ne_root ne.symm g)
  rw [h] at a
  rw [g] at b
  exact lt_asymm a b

structure Collapse (A : Rooting V) (r : V → V) : Prop where
  fixed : r A.root = A.root
  twice : ∀ x, r (r x) = r x
  down : ∀ x, r x = A.root ∨ r x = x ∨ A.depth (r x) < A.depth x

structure Small (A : Rooting V) (r : V → V) (D : ℕ) (f : V → ℕ) : Prop where
  root : f A.root = 0
  limit : ∀ x, f x ≤ D
  fiber : ∀ x y, f x = f y ↔ r x = r y
  pay : ∀ x, f x ≠ 0 → ∃ y, r y = y ∧ y ≠ A.root ∧
    Nat.dist (f y) (f (A.parent y)) = f x

omit [Fintype V] in
theorem Small.zero {r : V → V} (h : Small A r D f) (hr : Collapse A r) :
    f x = 0 ↔ r x = A.root := by
  rw [← h.root,h.fiber,hr.fixed]

theorem reduce (one : Root.Principle.{u}) {r : V → V} (h : Collapse A r)
    (size : Root.Λ*Fintype.card V ≤ D) : ∃ f, Small A r D f := by
  classical
  let W := {x : V // r x = x}
  let p (x : V) : W := ⟨r x,h.twice x⟩
  let root : W := ⟨A.root,h.fixed⟩
  let parent (x : W) := p (A.parent x.val)
  let dep (x : W) := if x.val = A.root then 0 else A.depth x.val + 1
  have fixed : parent root = root := Subtype.ext (show r (A.parent A.root) = A.root by
    rw [A.fixed,h.fixed])
  have fall (x : W) (hne : x ≠ root) : dep (parent x) < dep x := by
    have ne : x.val ≠ A.root := fun g => hne (Subtype.ext g)
    have less := A.fall x.val ne
    change (if r (A.parent x.val) = A.root then 0 else A.depth (r (A.parent x.val)) + 1) < _
    conv => rhs; unfold dep; rw [if_neg ne]
    rcases h.down (A.parent x.val) with hr | hr | hr
    · rw [if_pos hr]; omega
    · rw [hr]; split <;> omega
    · split <;> omega
  let B : Rooting W := ⟨root,parent,dep,fixed,fall⟩
  obtain ⟨g,inj,hz,hb,perm⟩ := one B
  have card : Fintype.card W ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have eq (x : W) : p x.val = x := Subtype.ext x.property
  refine ⟨g ∘ p,?_,?_,?_,?_⟩
  · have er : p A.root = B.root := Subtype.ext h.fixed
    rw [Function.comp_apply,er,hz]
  · intro x
    exact (hb _).trans ((Nat.mul_le_mul_left _ card).trans size)
  · intro x y
    simp only [Function.comp_apply,inj.eq_iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  · intro x nx
    have hm : g (p x) ∈ (univ.toList.map g) := List.mem_map_of_mem (by simp)
    obtain ⟨y,_,he⟩ := List.mem_map.mp (perm.symm.subset hm)
    have hy : y.val ≠ A.root := by
      intro hr
      have hy : y = B.root := Subtype.ext hr
      rw [hy,B.fixed] at he
      exact nx (by simpa [Function.comp_def,Nat.dist] using he.symm)
    refine ⟨y.val,y.property,hy,?_⟩
    rw [Function.comp_apply,eq]
    exact he

#print axioms reduce

end Cut.Double
