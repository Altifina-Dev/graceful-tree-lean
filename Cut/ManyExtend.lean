import Cut.ManyComplete

/-! All ordinary choices extend. The center loses at most one full
low digit interval for each high reserve row. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

variable {b h m r d D : ℕ} {R S : List Row} {f : Row → List Row}

theorem weaken {L : List Row} (p : Partial r L) (sm : r ≤ m) : Partial m L :=
  ⟨p.1,fun u hu => ⟨(p.2 _ hu).1,fun i =>
    mem_band.mpr ((mem_band.mp ((p.2 _ hu).2 i)).trans (by exact_mod_cast sm))⟩⟩

theorem space (g : Grid b h R S) (ok : ∀ t ∈ S, Partial r (f t))
    (fit : radius r h ≤ m) (large : radius r b ≤ m) :
    size (radius r h) + (fill r S f).length ≤ size m := by
  let V := (fill r S f).map (col 0)
  have tail : Partial b S := by
    refine ⟨fun i => ?_,fun u hu => g.good.2 _ (List.mem_append_right _ hu)⟩
    have := g.good.1 i
    rw [List.map_append] at this
    exact (List.nodup_append.mp this).2.1
  have p := weaken (filled tail ok) large
  have sub : V.toFinset ⊆ band m \ band (radius r h) := by
    intro x hx
    have hit := List.mem_toFinset.mp hx
    refine mem_sdiff.mpr ⟨low_coord p hit,?_⟩
    obtain ⟨a,ha,y,hy,rfl⟩ := column.mp hit
    rw [← level_le,put_level _ (low_coord (ok _ ha) hy)]
    have n := g.outside a ha 0
    rw [mem_band,abs_le] at n
    omega
  have sc := card_le_card sub
  have s : band (radius r h) ⊆ band m := fun x hx =>
    mem_band.mpr ((mem_band.mp hx).trans (by exact_mod_cast fit))
  unfold V at sc
  rw [card_sdiff_of_subset s,band_card,band_card,List.toFinset_card_of_nodup (p.1 0),
    List.length_map] at sc
  unfold size
  omega

theorem extend (g : Grid b h R S) (ok : ∀ t ∈ S, Partial r (f t))
    (mass : ∀ t ∈ S, size r ≤ (f t).length + d) (pd : 0 < D)
    (lowMatch : Exchange.MatchCentered r (r/D))
    (middle : Exchange.MatchCentered (radius r h) (radius r h / D))
    (reserve : R.length*D ≤ h) (fit : h ≤ b)
    (large : radius r b ≤ m) (extent : m ≤ radius r (b+1))
    (margin : size m ≤ size b * size r + 2*size b)
    (room : 12*(8^(b+1)*(2*size b + size b*d)) ≤ r) :
    ∃ Q, Full m Q ∧ fill r S f ⊆ Q := by
  have sym : Symm (band r) := by
    intro x hx
    rwa [mem_band,abs_neg,← mem_band]
  obtain ⟨L,valid,cover⟩ := solve lowMatch Subset.rfl sym
    (by rw [band_card]; exact Nat.le_add_right _ _)
  have len : L.length = size r := (ordinary_size valid cover).trans (band_card _)
  refine completed (weaken (separate g.good (fun _ _ => valid) ok) large)
    (rich g valid cover) extent (outside_count g cover ok mass margin) room middle ?_
  have center : radius r h ≤ m := (Nat.add_le_add (Nat.mul_le_mul_right (size r) fit) le_rfl).trans large
  have enough := space g ok center large
  have allowed : R.length*size r ≤ radius r h/D := by
    rw [Nat.le_div_iff_mul_le pd,mul_right_comm]
    exact (Nat.mul_le_mul_right _ reserve).trans (Nat.le_add_right _ _)
  rw [List.length_append,fill_length,len]
  omega

#print axioms extend
end
end Cut.Many
