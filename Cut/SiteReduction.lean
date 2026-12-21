import Cut.SiteInsert

/-!
The exterior construction is the sole remaining input to the
dispersed case once compression is supplied.
-/

namespace Cut.Piles

open G57 Finset Compress
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {A B : Finset V} {χ : V → Bool}
    {T : Rooting B} {w x : B} {t weight : V → ℕ} {C K : ℕ}

theorem Ready.compressed (r : Ready R A χ t weight C K) (j : Result R A χ B T w x) :
    Small T w x (A.subtype (· ∈ B)) (fun v => χ v.val) (fun v => t v.val)
      (fun v => weight v.val) C K (Fintype.card V) := by
  have a := (copies_restrict (fun _ => 1) j.sites).length_eq
  simp only [List.length_map,copies_length,sum_const,smul_eq_mul,mul_one] at a
  refine ⟨?_,?_,?_,?_,j.first,j.second,j.apart,j.proper⟩
  · rw [j.root]
    exact r.toRich.restrict j.sites
  · rw [Fintype.card_coe,a]
    exact j.small
  · rw [Fintype.card_coe]
    exact card_le_univ B
  rw [mem_subtype,j.root]
  exact r.start

theorem Place.complete (p : Place.{u} C K)
    (compress : ∀ {V : Type u} [Fintype V], Principle (V := V)) : Completion.{u} C K := by
  intro V _ R A χ t weight r n size
  obtain ⟨B,T,w,x,j⟩ := compress R A χ r.proper r.start r.other
  apply insert_leaves j size
  apply p _ _ _ _ _ _ _ _ _ (r.compressed j)
  have e := (copies_restrict t j.sites).length_eq
  rw [List.length_map,copies_length,copies_length] at e
  rw [e,size]

theorem Place.dispersed (p : Place.{u} C K)
    (compress : ∀ {V : Type u} [Fintype V], Principle (V := V))
    (k : 2 ≤ K) (c : 2*(100*Root.Λ) ≤ C) : Dispersed.{u} :=
  Piles.dispersed k c (p.complete compress)

#print axioms Place.dispersed

end Cut.Piles
