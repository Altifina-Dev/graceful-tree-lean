import Cut.FinePassPrepare

/-!
Each connection receives whole packets. The alternating order of
its itinerary preserves the sum of their charges, and its extra
path, if any, is even. This gives a separate balance for each chain.
-/

namespace Cut.Join

open List Exchange Packets

variable {k K D N h n₁ n₂ A B H M : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux}
    {ss : List Start} {qs : List Packet} {j d mate len : ℕ → ℕ} {ps ws : List Path}
    {aux : Paths} {w : Aux → ℤ}

private def visit_charge (w : Aux → ℤ) (z : Stop) : ℤ := if z.1 then w z.2 else 0

private theorem neutral_flatten (good : ∀ q ∈ qs, neutral w q) : neutral w qs.flatten := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,good⟩ := forall_mem_cons.mp good
    rw [neutral,flatten_cons,map_append,sum_append,hq,zero_add]
    exact ih good

private theorem Prepared.extra_free (prep : Prepared K D h cs xs ys ss qs)
    (signs : Signed w ys) {q : Start} (hq : q ∈ ss) :
    ((q.used true).map w).sum = 0 := by
  have he (y) (hy : y ∈ q.used true) : w y = 0 := by
    have hm := prep.inner.symm.subset (mem_append_left _ (mem_flatMap.mpr ⟨q,hq,hy⟩))
    exact (signs.2 _ hm).2.2.mp (Start.even_extra (prep.extras _ hq) hy)
  rw [map_congr_left he,map_const',sum_replicate]
  simp

private theorem sum_visits {q : Start} {rs : Packet}
    (free : ((q.used true).map w).sum = 0) (good : neutral w rs) :
    ((visits q rs).map (visit_charge w)).sum = 0 := by
  have h := ((visits_perm q rs).map (visit_charge w)).sum_eq
  have ho (l : List Aux) : ((tagged false l).map (visit_charge w)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [tagged,map_cons,map_cons,sum_cons]
      exact (zero_add _).trans ih
  have hi (l : List Aux) : (tagged true l).map (visit_charge w) = l.map w := by
    rw [tagged,map_map]
    rfl
  rw [h,map_append,map_append,map_append,sum_append,sum_append,sum_append,ho,ho,hi,hi,
    free,map_map,zero_add,zero_add,zero_add]
  exact good

theorem Complete.journey_balance
    (c : Complete k K D N h n₁ n₂ A B H M old₁ old₂ cs xs ys ss qs j d mate len ps ws)
    (outer : ∀ x ∈ xs, (piece aux (false,x)).filter (missed u.cut) = [])
    (signs : Signed (charge u.cut aux) ys)
    (good : ∀ q ∈ qs, neutral (charge u.cut aux) q)
    {i : ℕ} (hi : i < cs.length) :
    balance u.cut ((journey ss qs j i).flatMap (piece aux)) = 0 := by
  have hs : i < ss.length := c.starts_length.symm ▸ hi
  have hb : ∀ q ∈ block qs j i, neutral (charge u.cut aux) q := by
    intro q hq
    have hm : q ∈ (range cs.length).flatMap (block qs j) :=
      mem_flatMap.mpr ⟨i,mem_range.mpr hi,hq⟩
    rw [block_all c.plan] at hm
    exact good q hm
  have he (z) (hz : z ∈ journey ss qs j i) :
      balance u.cut (piece aux z) = visit_charge (charge u.cut aux) z := by
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (c.all_visits.subset
      (mem_flatMap.mpr ⟨i,mem_range.mpr hi,hz⟩))
    rcases mem_append.mp hv with hv | hv
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      change balance u.cut (piece aux (false,x)) = 0
      rw [balance,outer _ hx]
      rfl
    · obtain ⟨y,_,rfl⟩ := mem_map.mp hv
      rfl
  rw [balance_flat,map_congr_left he]
  exact sum_visits (c.packets.extra_free (signs.credited _) (item_mem hs))
    (neutral_flatten hb)

#print axioms Complete.journey_balance

end Cut.Join
