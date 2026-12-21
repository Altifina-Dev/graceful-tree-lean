import Cut.DoubleInterface

/-!
A label is paid if it occurs as a length, or is the reflection of
a length available for a new leaf at P. Giving each such length to
one new leaf suffices. Containment and equality of sizes then give
the permutation, including uniqueness of all the lengths.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

def Hit (R : Rooting V) (f : V → ℕ) (i : ℕ) : Prop :=
  i = 0 ∨ ∃ x y, R.graph.Adj x y ∧ Nat.dist (f x) (f y) = i

def Paid (R : Rooting V) (f : V → ℕ) (D P i : ℕ) : Prop :=
  Hit R f i ∨ ∃ j, Hit R f j ∧ P-D ≤ j ∧ j ≤ P+D ∧
    (∀ x, f x ≠ j) ∧ Nat.dist P j = i

omit [Fintype V] in
theorem Paid.edge (h : R.graph.Adj x y) (eq : Nat.dist (f x) (f y) = t) :
    Paid R f D P t := .inl (.inr ⟨x,y,h,eq⟩)

omit [Fintype V] in
theorem Paid.zero : Paid R f D P 0 := .inl (.inl rfl)

omit [Fintype V] in
theorem Paid.move (h : R.graph.Adj x y) (ht : t ≤ D)
    (hi : Nat.dist P (Nat.dist (f x) (f y)) = t)
    (free : ∀ z, f z ≠ Nat.dist (f x) (f y)) : Paid R f D P t := by
  refine .inr ⟨_,.inr ⟨x,y,h,rfl⟩,?_,?_,free,hi⟩ <;> unfold Nat.dist at hi ⊢ <;> omega

theorem Hit.mem (h : Hit R f t) :
    t ∈ univ.toList.map (fun x => Nat.dist (f x) (f (R.parent x))) := by
  apply List.mem_map.mpr
  rcases h with rfl | ⟨x,y,adj,rfl⟩
  · exact ⟨R.root,by simp,by simp [R.fixed,Nat.dist]⟩
  rcases (R.adj_iff.mp adj).2 with h | h
  · exact ⟨x,by simp,by rw [h]⟩
  · exact ⟨y,by simp,by rw [h]; unfold Nat.dist; omega⟩

theorem restore (size : Root.Λ*Fintype.card V ≤ D)
    (hz : f u₀ = 0) (hp : f v = P) (inj : Function.Injective f)
    (active : ∀ x, a x → f x ≤ D ∨ (P ≤ f x ∧ f x ≤ P+D))
    (bounds : ∀ x, f x ≤ D ∨ (P-D ≤ f x ∧ f x ≤ P+D))
    (cover : ∀ x, Paid R f D P (f x)) : Restored R a u₀ v D P := by
  classical
  let pay := univ.toList.map (fun x => Nat.dist (f x) (f (R.parent x)))
  let labels := univ.toList.map f
  let spare (i : ℕ) := P-D ≤ i ∧ i ≤ P+D ∧ ∀ z, f z ≠ i
  let extra := (pay.toFinset.filter spare).toList
  have mem (i : ℕ) : i ∈ extra ↔ i ∈ pay ∧ spare i := by simp [extra]
  have len : extra.length ≤ D := by
    have hc : extra.length ≤ pay.length := by
      rw [show extra.length = (pay.toFinset.filter spare).card from Finset.length_toList _]
      exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
    have hh : pay.length = Fintype.card V := by simp [pay]
    have pos : 0 < Root.Λ := by unfold Root.Λ; positivity
    exact hc.trans (hh ▸ (Nat.le_mul_of_pos_left _ pos).trans size)
  have nd : (labels ++ extra).Nodup := by
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map inj,Finset.nodup_toList _,?_⟩
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact ((mem j).mp hj).2.2.2 x
  refine ⟨f,extra,hz,hp,inj,active,len,nd,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      exact bounds x
    exact .inr ⟨((mem i).mp hi).2.1,((mem i).mp hi).2.2.1⟩
  · apply Subperm.perm_of_length_le _ (by simp)
    apply List.subperm_of_subset nd
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      rcases cover x with h | ⟨j,h,h₁,h₂,hn,he⟩
      · exact List.mem_append_left _ h.mem
      exact List.mem_append_right _ (List.mem_map.mpr ⟨j,(mem j).mpr ⟨h.mem,h₁,h₂,hn⟩,he⟩)
    exact List.mem_append_left _ ((mem i).mp hi).1

#print axioms restore

end Cut.Double
