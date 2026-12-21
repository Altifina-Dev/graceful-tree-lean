import Cut.PortTerminal

/-! Complete the matching after a contraction. Deleting a row can
eliminate at most one central request in each column. -/

namespace Cut.Fibers
open List Tiles

theorem terminal_after {s h : ℕ} {K : ℤ} {D term : Fin 3 → List ℤ}
    {L burned intact done : List Row}
    (hs : 2 ≤ s) (hk : 10^10 ≤ K) (small : 10000000*(s : ℤ) ≤ K)
    (len : ∀ c, (term c).length = s) (bounds : ∀ c, ∀ x ∈ term c, |x| ≤ K)
    (total : (term 0).sum + (term 1).sum + (term 2).sum = 0)
    (width : 6*K < (h : ℤ)) (loss : (burned.length : ℤ) ≤ K/1000000)
    (split : L.Perm (burned ++ intact))
    (packets : ∀ c x, |x| ≤ 6*K → Clear x → packet h c x ∈ L)
    (balanced : ∀ a ∈ done ++ intact, a.Balanced)
    (coverage : ∀ c, (D c).Perm (term c ++ (done ++ intact).map (col c))) :
    ∃ T : List Row, (∀ a ∈ T, a.Balanced) ∧ ∀ c, (D c).Perm (T.map (col c)) := by
  let damaged := fun c => (burned.map (col c)).toFinset
  have hd (c) : ((damaged c).card : ℤ) ≤ K/1000000 := by
    have le := toFinset_card_le (burned.map (col c))
    rw [length_map] at le
    unfold damaged
    omega
  have left (c x) (bx : |x| ≤ 6*K) (cx : Clear x) (hx : x ∉ damaged c) :
      packet h c x ∈ intact := by
    rcases mem_append.mp (split.mem_iff.mp (packets c x bx cx)) with hb | hi
    · exact (hx (mem_toFinset.mpr (mem_map.mpr ⟨_,hb,packet_col h c x⟩))).elim
    · exact hi
  obtain ⟨U,good,perm⟩ := terminal hs hk small hd len bounds total width
    (fun a ha => balanced a (mem_append.mpr (Or.inr ha))) left
  refine ⟨done ++ U, ?_, ?_⟩
  · intro a ha
    exact (mem_append.mp ha).elim (fun ha => balanced a (mem_append.mpr (Or.inl ha))) (good a)
  · intro c
    refine (coverage c).trans ?_
    rw [map_append, map_append]
    exact (perm_append_comm_assoc ..).trans ((perm c).append_left _)

#print axioms terminal_after

end Cut.Fibers
