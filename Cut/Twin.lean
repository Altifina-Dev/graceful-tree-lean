import Cut.TwinInventory

/-!
Numerical completion for two large parents. The positive labels and
payments already used form the same list up to permutation. Outside
the middle interval give every remaining position to zero. Peel off
two reflected blocks for the high and low small piles, and fill the
center at the two large parents.
-/

namespace Cut.Twin
open List

variable {N P D L a b : ℕ} {S req ys xs : List ℕ}

theorem middle (ev : Even P) (width : 2*L ≤ P)
    (hy : ∀ i ∈ ys, 1 ≤ i ∧ i ≤ D) (hx : ∀ i ∈ xs, 1 ≤ i ∧ i ≤ D)
    (ha : 2*D ≤ a) (hb : 2*D ≤ b)
    (size : 2*ys.length+2*xs.length+a+b = P+1-2*L) :
    Fill (requests P true ys ++ requests P false xs ++ replicate a 0 ++ replicate b P)
      (band P L) := by
  have two : 2*(L+(ys.length+D)+(xs.length+D)) ≤ P := by
    obtain ⟨v,hv⟩ := ev
    omega
  have one : 2*(L+(ys.length+D)) ≤ P := by omega
  have upper := fill_slab true hy one
  have lower := fill_slab false hx two
  have rest := finish_band (a := a-2*D) (b := b-2*D) ev two (by omega)
  apply (upper.append (lower.append rest)).permute _
    (((split_band two).append_left _).trans (split_band one))
  have s0 : replicate a 0 = replicate (2*D) 0 ++ replicate (a-2*D) 0 := by
    rw [← replicate_add,Nat.add_sub_of_le ha]
  have sP : replicate b P = replicate (2*D) P ++ replicate (b-2*D) P := by
    rw [← replicate_add,Nat.add_sub_of_le hb]
  rw [s0,sP,perm_iff_count]
  intro x
  simp only [filler,Bool.false_eq_true,if_false,if_true,count_append]
  omega

private theorem exterior (lo : P+D ≤ N) (wide : 4*D < P)
    (sd : S.Nodup) (whereS : ∀ i ∈ S, (1 ≤ i ∧ i ≤ D) ∨ (P-D ≤ i ∧ i ≤ P+D)) :
    ∃ zs, (zs ++ band P (D+1) ++ S).Perm (range' 1 N) := by
  have clean : (band P (D+1) ++ S).Nodup := by
    refine nodup_append.mpr ⟨nodup_range',sd,?_⟩
    intro i hi j hj
    have := mem_band.mp hi
    have := whereS j hj
    omega
  have sub : band P (D+1) ++ S ⊆ range' 1 N := by
    intro i hi
    rw [mem_range'_1]
    rcases mem_append.mp hi with h | h
    · have := mem_band.mp h
      omega
    · have := whereS i h
      omega
  obtain ⟨zs,part⟩ := complement clean nodup_range' sub
  refine ⟨zs,?_⟩
  rw [append_assoc]
  exact perm_append_comm.trans part

/-- S records both columns already spent. No bound on its size beyond
membership in the two end regions is needed. The high offsets may
vary among the small piles. Only P must be even. -/
theorem complete (d : 1 ≤ D) (ev : Even P) (lo : P+D ≤ N) (hi : N ≤ P+D+1)
    (wide : 4*D < P) (sd : S.Nodup)
    (band : ∀ i ∈ S, (1 ≤ i ∧ i ≤ D) ∨ (P-D ≤ i ∧ i ≤ P+D))
    (size : req.length + S.length = N)
    (left : 20*D ≤ req.count 0) (right : 20*D ≤ req.count P)
    (bounds : ∀ p ∈ req, p ≤ D ∨ (P ≤ p ∧ p ≤ P+D))
    (pairs : ∀ p, p ≠ 0 → p ≠ P → Even (req.count p)) :
    ∃ rs : List Row, (rs.map Row.p).Perm req ∧
      (rs.map Row.x ++ S).Perm (range' 1 N) ∧ (rs.map Row.pay ++ S).Perm (range' 1 N) := by
  obtain ⟨zs,slots⟩ := exterior lo wide sd band
  obtain ⟨ys,xs,hy,hx,part⟩ := unpack (by omega : D < P) bounds pairs
  have total := slots.length_eq
  simp only [Twin.band,length_append,length_range'] at total
  have cost := part.length_eq
  simp only [requests,length_append,length_map,length_replicate] at cost
  have enough : zs.length + 2*D ≤ req.count 0 := by omega
  have mid := middle (L := D+1) (a := req.count 0-zs.length) (b := req.count P)
    ev (by omega) hy hx (by omega) (by omega) (by omega)
  have allot : Fill req (zs ++ Twin.band P (D+1)) := by
    apply ((at_zero zs).append mid).permute _ (.refl _)
    apply Perm.trans _ part
    have split : replicate (req.count 0) 0 =
        replicate zs.length 0 ++ replicate (req.count 0-zs.length) 0 := by
      rw [← replicate_add,Nat.add_sub_of_le (by omega)]
    rw [split,perm_iff_count]
    intro x
    simp only [count_append]
    omega
  obtain ⟨rs,ps,labels,payments⟩ := allot
  exact ⟨rs,ps,(labels.append_right _).trans slots,(payments.append_right _).trans slots⟩

/-- Equivalently, each new column permutes the entries left over. -/
theorem free_column {xs : List ℕ} (h : (xs ++ S).Perm (range' 1 N)) :
    xs.Perm ((range' 1 N).filter (· ∉ S)) := by
  have nr : (range' 1 N).Nodup := nodup_range'
  have nd := h.symm.nodup nr
  obtain ⟨clean,_,apart⟩ := nodup_append.mp nd
  apply (perm_ext_iff_of_nodup clean (nr.filter _)).mpr
  intro i
  simp only [mem_filter,decide_eq_true_eq,← h.mem_iff,mem_append]
  exact ⟨fun hi => ⟨.inl hi,fun hs => apart i hi i hs rfl⟩,
    fun hi => hi.1.resolve_right hi.2⟩

#print axioms complete
#print axioms free_column

end Cut.Twin
