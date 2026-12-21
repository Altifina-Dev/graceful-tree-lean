import Cut.ScaleHighFits

/-!
Select the scale and the supplier plan from the number of sites.
The at most three labels above the last multiple of four are a
separate payment at zero.
-/

namespace Cut.ScaleHigh
open List

theorem supply {k : ℤ} (big : minSites ≤ k) :
    ∃ S ss rows, Chosen k S ∧ Plan S ss rows := by
  obtain ⟨S,choice⟩ := select_scale big
  obtain ⟨rows,done⟩ := plan choice.large
  exact ⟨S,_,rows,choice,done⟩

noncomputable def excess (N : ℤ) := (Finset.Icc (4*(N/4)+1) N).toList

theorem excess_small (N : ℤ) : (excess N).length ≤ 3 := by
  rw [excess,Finset.length_toList,Int.card_Icc]
  omega

theorem excess_pays {N : ℤ} (pos : 0 ≤ N) : (excess N).map (fun i => |i-0|) = excess N := by
  refine (map_congr_left (g := id) (fun i hi => ?_)).trans (map_id _)
  rw [excess,Finset.mem_toList,Finset.mem_Icc] at hi
  simp only [id_eq,sub_zero,abs_of_nonneg (show 0 ≤ i by omega)]

theorem excess_append {N : ℤ} (pos : 0 ≤ N) :
    ((Finset.Icc 0 (4*(N/4))).toList ++ excess N).Perm (Finset.Icc 0 N).toList := by
  have nd : ((Finset.Icc 0 (4*(N/4))).toList ++ excess N).Nodup := by
    refine nodup_append.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro i hi j hj
    rw [Finset.mem_toList,Finset.mem_Icc] at hi
    rw [excess,Finset.mem_toList,Finset.mem_Icc] at hj
    omega
  apply (perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr
  intro i
  simp only [mem_append,excess,Finset.mem_toList,Finset.mem_Icc]
  omega

#print axioms supply
#print axioms excess_append

end Cut.ScaleHigh
