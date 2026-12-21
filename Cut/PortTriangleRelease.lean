import Cut.PortTriangle

/-!
Spend three available packets for each outgoing row, put back its two
companions, and return the incoming rows. The permutation identity is
columnwise, with the original order of requests kept on the right.
-/

namespace Cut.Fibers
open List Tiles

variable {s h : ℕ} {K : ℤ} {req : Fin 3 → List ℤ} {damaged : Fin 3 → Finset ℤ}
    {L : List Row}

theorem triangle_release (hs : 3 ≤ s) (hk : 10^10 ≤ K) (small : 100000*(s : ℤ) ≤ K)
    (hd : ∀ c, ((damaged c).card : ℤ) ≤ K/10000)
    (len : ∀ c, (req c).length = s) (nd : ∀ c, (req c).Nodup)
    (total : (req 0).sum + (req 1).sum + (req 2).sum = 0)
    (avail : ∀ c, ∀ x ∈ req c, |x| ≤ K ∧ Clear x ∧ x ∉ damaged c)
    (width : 6*K < (h : ℤ)) (balanced : ∀ a ∈ L, a.Balanced)
    (packets : ∀ c x, |x| ≤ 6*K → Clear x → x ∉ damaged c → packet h c x ∈ L) :
    ∃ T : List Row, (∀ a ∈ T, a.Balanced) ∧
      ∀ c, (L.map (col c)).Perm (req c ++ T.map (col c)) := by
  obtain ⟨A,B,dA,_,a,b,columns,clear⟩ := triangle hs hk small hd len nd total avail
  have central (u : Row) (hu : u ∈ A) : Central h u :=
    fun c => lt_of_le_of_lt (clear u hu c).1 width
  have use (u : Row) (hu : u ∈ A) (c : Fin 3) : packet h c (col c u) ∈ L := by
    obtain ⟨size,ok,free⟩ := clear u hu c
    exact packets c _ size ok free
  obtain ⟨U,_,ok,cols⟩ := Tiles.release balanced dA central a use
  let V := A.flatMap (leaveTwo h) ++ U
  refine ⟨B ++ V,fun z hz => (mem_append.mp hz).elim (b z) (ok z),?_⟩
  intro c
  apply (cols c).trans
  change ((A ++ V).map (col c)).Perm _
  rw [map_append]
  conv => rhs; rw [map_append,← append_assoc]
  exact (columns c).append_right _

/-- If the original columns have no repeats, none of the requests survives
in its column, and the remaining entries are still distinct. -/
theorem triangle_residual {T : List Row} (hd : Distinct L)
    (columns : ∀ c, (L.map (col c)).Perm (req c ++ T.map (col c))) :
    Distinct T ∧ (∀ c x, x ∈ T.map (col c) ↔ x ∈ L.map (col c) ∧ x ∉ req c) := by
  have sep (c) := nodup_append.mp ((columns c).nodup (hd c))
  refine ⟨fun c => (sep c).2.1, ?_⟩
  intro c x
  rw [(columns c).mem_iff, mem_append]
  exact ⟨fun hx => ⟨Or.inr hx, fun ha => (sep c).2.2 x ha x hx rfl⟩,
    fun h => h.1.resolve_left h.2⟩

#print axioms triangle_release
#print axioms triangle_residual

end Cut.Fibers
