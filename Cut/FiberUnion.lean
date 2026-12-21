import Cut.FiberContract
import Cut.TilesClear

/-! Join the ordinary and clear rows. In the central interval the
only possible omissions are gaps in the clear matching. -/

namespace Cut.Fibers
open Tiles Finset

theorem join_clear {m : ℤ} {T : List Row} (big : Large m) (nd : Distinct T)
    (ok : ∀ a ∈ T, a.Balanced ∧ ∀ c, |col c a| ≤ m ∧ ¬ Clear (col c a))
    (filled : ∀ c x, |x| ≤ m-3434*R → ¬ Clear x → x ∈ T.map (col c))
    (sp : Spares m T) :
    ∃ L : List Row, Distinct L ∧ (∀ a ∈ L, a.Balanced ∧ ∀ c, |col c a| ≤ m) ∧
      2*m+1 ≤ (L.length : ℤ)+8000*R ∧ Spares m L ∧
      ∀ c t, |t| ≤ 6*(m/500) → Clear t → packet (clearHeight m) c t ∈ L := by
  obtain ⟨dist,inside,gaps,packets⟩ := clear_matching big
  refine ⟨T ++ clearMatching m, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [List.map_append]
    refine (nd c).append (dist c) ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,e⟩ := List.mem_map.mp hy
    exact ((ok a ha).2 c).2 (e ▸ ((inside b hb).2 c).2)
  · intro a ha
    rcases List.mem_append.mp ha with ht | hc
    · exact ⟨(ok a ht).1,fun c => ((ok a ht).2 c).1⟩
    · exact ⟨(inside a hc).1,fun c => ((inside a hc).2 c).1⟩
  · let A := ((T ++ clearMatching m).map (col 0)).toFinset
    let B := clearLabels m \ ((clearMatching m).map (col 0)).toFinset
    have sub : Icc (-(m-3434*R)) (m-3434*R) ⊆ A ∪ B := by
      intro x hx
      have bd := abs_le.mpr (mem_Icc.mp hx)
      by_cases hc : Clear x
      · by_cases hm : x ∈ (clearMatching m).map (col 0)
        · apply mem_union_left
          unfold A
          rw [List.mem_toFinset,List.map_append]
          exact List.mem_append.mpr (Or.inr hm)
        · apply mem_union_right
          exact mem_sdiff.mpr ⟨mem_clearLabels.mpr ⟨bd.trans (by unfold R P Q; omega),hc⟩,
            fun h => hm (List.mem_toFinset.mp h)⟩
      · apply mem_union_left
        unfold A
        rw [List.mem_toFinset,List.map_append]
        exact List.mem_append.mpr (Or.inl (filled 0 x bd hc))
    have cap := (card_le_card sub).trans (card_union_le _ _)
    rw [Int.card_Icc] at cap
    have ha : A.card ≤ (T ++ clearMatching m).length := by
      simpa only [List.length_map] using List.toFinset_card_le ((T ++ clearMatching m).map (col 0))
    have hb : (B.card : ℤ) ≤ 200*R := gaps 0
    unfold R P Q at cap hb ⊢
    omega
  · intro B hb i x lo hi
    obtain ⟨j,k,a,b,ha,hb',rest⟩ := sp B hb i x lo hi
    exact ⟨j,k,a,b,List.mem_append.mpr (Or.inl ha),List.mem_append.mpr (Or.inl hb'),rest⟩
  · intro c t ht hc
    exact List.mem_append.mpr (Or.inr (packets c t ht hc))

#print axioms join_clear

end Cut.Fibers
