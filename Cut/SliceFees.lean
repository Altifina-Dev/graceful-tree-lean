import Cut.SliceValue

/-!
For every outside vertex, the cost of the edge to its old neighbor
is computed from the corresponding relative coordinate. An edge
within the outside forest uses the difference of the two new labels.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh List Restore.Signed
open Boundary (labelAt vertices treeValues relative coord internalFee knownFee)
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {H A : Finset V} {χ : V → Bool}
    {f : V → Slot} {S P : ℤ} {w x : V} {t : Out H → ℤ}

theorem outside_fees (p : Closed R H) (χ : V → Bool)
    (tag : V → V) (P S : ℤ) (f : V → Slot) (g : Out H → Option Boundary.Task)
    (t : Out H → ℤ) :
    ((pairs R H χ).map (key R)).map (Compress.cost R (value P S f H t)) =
      (vertices (Out H)).flatMap (fun x =>
        ((frame R H χ tag S f g).old x).toList.map (knownFee P S t x)) ++
      (frame R H χ tag S f g).edges.map (internalFee P S t) := by
  rw [List.map_map,pairs,List.map_append,links,map_flatMap,List.map_map]
  apply congrArg₂ List.append
  · apply congrArg (fun r => (vertices (Out H)).flatMap r)
    funext x
    simp only [frame,Option.toList_map,List.map_map]
    apply map_congr_left
    intro y hy
    obtain ⟨hy',e⟩ := mem_near.mp ((mem_earlier p x y).mp hy)
    simp only [Function.comp_apply,knownFee]
    rw [key_fee _ e,at_new,at_old P S f t hy']
    have h : coord P S true (relative S (f y)) = (f y).label (2*P) :=
      Boundary.relative_label S P (f y)
    rw [h]
  apply map_congr_left
  rintro ⟨i,j⟩ h
  have e := (mem_direct.mp (mem_toList.mp h)).2.2
  simp only [Function.comp_apply,internalFee]
  rw [key_fee _ e,at_new,at_new]

theorem values_pay (p : Placed S R w x A χ true H f) (z : Path R w x χ)
    (a : Large S) (wide : 12*T S ≤ P) (old : Closed R H)
    (tag : V → V) (g : Out H → Option Boundary.Task)
    (t : Out H → ℤ) {ys ds : List ℤ}
    (h : ((paid R H).toList.map (edgeCost R f)).Perm
      (ys.map Boundary.short ++ ds.map (fun d => ⟨true,d⟩))) :
    (univ.toList.map (Compress.cost R (value P S f H t))).Perm
      (treeValues P S ys ds (frame R H χ tag S f g) t) := by
  apply Perm.trans ((split_keys old z.proper).map _)
  rw [List.map_append,treeValues]
  exact (paid_values p a wide t h).append (Perm.of_eq (outside_fees old χ tag P S f g t))

end Cut.Slice
