import Cut.SliceKeys

/-!
The lists of positions for the vertex and edge columns are exact
permutations before numerical coordinates are chosen.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh List BalanceDepth
open Boundary (vertices relative neighbors)
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {H : Finset V} {χ : V → Bool}

theorem split_keys (p : Closed R H) (pr : Compress.Proper R χ) :
    univ.toList.Perm ((paid R H).toList ++ (pairs R H χ).map (key R)) := by
  have nd : ((paid R H).toList ++ (pairs R H χ).map (key R)).Nodup := by
    refine nodup_append.mpr ⟨nodup_toList _,different_keys p χ,?_⟩
    intro x hx y hy e
    exact (mem_keys p pr y).mp hy (e ▸ mem_toList.mp hx)
  apply (perm_ext_iff_of_nodup (nodup_toList _) nd).mpr
  intro v
  simp [mem_keys p pr]
  exact em _

theorem split_vertices (H : Finset V) :
    univ.toList.Perm (H.toList ++ (vertices (Out H)).map Subtype.val) := by
  have nd : (H.toList ++ (vertices (Out H)).map Subtype.val).Nodup := by
    refine nodup_append.mpr ⟨nodup_toList _,(nodup_toList _).map
      (@Subtype.val_injective V (· ∉ H)),?_⟩
    intro x hx y hy e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact z.property (e ▸ mem_toList.mp hx)
  apply (perm_ext_iff_of_nodup (nodup_toList _) nd).mpr
  intro v
  simp only [List.mem_append,mem_toList,mem_univ,true_iff]
  by_cases hv : v ∈ H
  · exact .inl hv
  exact .inr (List.mem_map.mpr ⟨⟨v,hv⟩,by simp [vertices],rfl⟩)

noncomputable def frame (R : Rooting V) (H : Finset V) (χ : V → Bool) (tag : V → V)
    (S : ℤ) (f : V → Slot) (g : Out H → Option Boundary.Task) : Frame (Out H) V where
  block v := tag v.val
  side v := χ v.val
  old v := (earlier R H v).map (fun y => relative S (f y))
  task := g
  edges := (direct R H χ).toList

theorem size_labels (H : Finset V) :
    H.card + Fintype.card (Out H) = Fintype.card V := by
  simpa only [vertices,length_toList,card_univ,length_append,length_map] using
    (split_vertices H).length_eq.symm

theorem size_values (p : Closed R H) (pr : Compress.Proper R χ)
    (tag : V → V) (S : ℤ) (f : V → Slot) (g : Out H → Option Boundary.Task) :
    (arcs R H).card + 1 + ((neighbors (frame R H χ tag S f g) (vertices (Out H))).length +
      (frame R H χ tag S f g).edges.length) = Fintype.card V := by
  have n : R.root ∉ arcs R H := fun h => (mem_arcs.mp h).2.1 rfl
  have h := (split_keys p pr).length_eq.symm
  simp only [length_toList,card_univ,length_append,length_map,paid,card_insert_of_notMem n,
    pairs,links,length_flatMap] at h
  simp only [neighbors,frame,length_flatMap,Option.toList_map,length_map,length_toList]
  exact h

end Cut.Slice
