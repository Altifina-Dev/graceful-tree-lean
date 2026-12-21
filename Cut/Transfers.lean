import Cut.Routing
import Cut.Packets

/-!
Applying the growth lemma to the packet allocation in Section 8.

The entries of a and b are measured in pairs of edges. Actual path
lengths count single edges. Each packet supplies two named outer ends.
Use the first M packets in each group. At each internal boundary, send
the first required number of pairs of edges towards the preceding group.
Unused pairs exchange without transferring. This also applies at the
wrap from the last group to the first, where the deficiency is zero.
-/

namespace Cut.Transfers

open List Exchange Packets

variable {a b j d : ℕ → ℕ} {p s t H M : ℕ}

private theorem ordered (plan : Plan a b s t H M j d)
    {i k : ℕ} (hi : i ≤ k) (hk : k ≤ s) : j i ≤ j k := by
  induction k, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have := plan.room k hk
    have := ih (by omega)
    omega

private theorem slot_lt (plan : Plan a b s t H M j d)
    {i u : ℕ} (hi : i < s) (hu : u < M) : j i + u < t := by
  have : j (i + 1) ≤ j s := ordered plan hi le_rfl
  have := plan.room i hi
  rw [← plan.finishes]
  omega

private theorem slot_inj (plan : Plan a b s t H M j d)
    {i k u w : ℕ} (hi : i < s) (hk : k < s) (hu : u < M) (hw : w < M)
    (he : j i + u = j k + w) : i = k ∧ u = w := by
  have he' : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · have : j (i + 1) ≤ j k := ordered plan h hk.le
      have := plan.room i hi
      omega
    · exact h
    · have : j (k + 1) ≤ j i := ordered plan h hi.le
      have := plan.room k hk
      omega
  subst k
  exact ⟨rfl, Nat.add_left_cancel he⟩

private def prev (s i : ℕ) := if i = 0 then s - 1 else i - 1

private def next (s i : ℕ) := if i + 1 = s then 0 else i + 1

private theorem prev_lt {i : ℕ} (hi : i < s) : prev s i < s := by
  unfold prev
  split <;> omega

private theorem next_lt {i : ℕ} (hi : i < s) : next s i < s := by
  unfold next
  split <;> omega

private theorem next_prev {i : ℕ} (hi : i < s) : next s (prev s i) = i := by
  unfold next prev
  split <;> split <;> omega

private theorem prev_next {i : ℕ} (_hi : i < s) : prev s (next s i) = i := by
  unfold prev next
  split <;> split <;> omega

private def rank (M i u : ℕ) := M * i + u

private theorem rank_lt {i u : ℕ} (hi : i < s) (hu : u < M) : rank M i u < s * M := by
  have := Nat.mul_le_mul_right M hi
  rw [Nat.succ_mul, Nat.mul_comm i] at this
  unfold rank
  omega

private theorem rank_div {u : ℕ} (i : ℕ) (hu : u < M) : rank M i u / M = i := by
  rw [rank, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]

private theorem rank_mod {u : ℕ} (i : ℕ) (hu : u < M) : rank M i u % M = u := by
  rw [rank, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

private theorem as_rank (hm : 0 < M) {q : ℕ} (hq : q < s * M) :
    ∃ i u, i < s ∧ u < M ∧ q = rank M i u :=
  ⟨_, _, (Nat.div_lt_iff_lt_mul hm).mpr hq, Nat.mod_lt q hm, (Nat.div_add_mod q M).symm⟩

/-- At the boundary preceding group i, the first half gives up edges
and the second half receives them. -/
private def address (s t M : ℕ) (j : ℕ → ℕ) (q : ℕ) :=
  if q < s * M then j (q / M) + q % M
  else t + (j (prev s ((q - s * M) / M)) + (q - s * M) % M)

private theorem give_address {i u : ℕ} (hi : i < s) (hu : u < M) :
    address s t M j (rank M i u) = j i + u := by
  rw [address, if_pos (rank_lt hi hu), rank_div i hu, rank_mod i hu]

private theorem take_address {i u : ℕ} (_hi : i < s) (hu : u < M) :
    address s t M j (s * M + rank M i u) = t + (j (prev s i) + u) := by
  rw [address, if_neg (by omega), Nat.add_sub_cancel_left, rank_div i hu, rank_mod i hu]

private theorem address_cases (hm : 0 < M) {q : ℕ} (hq : q < 2 * (s * M)) :
    ∃ i u, i < s ∧ u < M ∧ (q = rank M i u ∨ q = s * M + rank M i u) := by
  by_cases h : q < s * M
  · obtain ⟨i,u,hi,hu,he⟩ := as_rank hm h
    exact ⟨i,u,hi,hu,Or.inl he⟩
  · obtain ⟨i,u,hi,hu,he⟩ := as_rank (s := s) (q := q - s * M) hm (by omega)
    exact ⟨i,u,hi,hu,Or.inr (by omega)⟩

theorem private_ends (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) :
    Inside 0 p ((range (2 * (s * M))).map (y ∘ address s t M j)) := by
  let L := (range (2 * (s * M))).map (address s t M j)
  have bound : L ⊆ range (2 * t) := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hw
    obtain ⟨i,u,hi,hu,h | h⟩ := address_cases hm (mem_range.mp hq)
    · rw [h, give_address hi hu, mem_range]
      have := slot_lt plan hi hu
      omega
    · rw [h, take_address hi hu, mem_range]
      have := slot_lt plan (prev_lt hi) hu
      omega
  have distinct : L.Nodup := by
    apply Nodup.map_on _ nodup_range
    intro q hq q' hq' he
    obtain ⟨i,u,hi,hu,h⟩ := address_cases hm (mem_range.mp hq)
    obtain ⟨k,w,hk,hw,h'⟩ := address_cases hm (mem_range.mp hq')
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    · rw [give_address hi hu, give_address hk hw] at he
      obtain ⟨rfl,rfl⟩ := slot_inj plan hi hk hu hw he
      rfl
    · rw [give_address hi hu, take_address hk hw] at he
      have := slot_lt plan hi hu
      omega
    · rw [take_address hi hu, give_address hk hw] at he
      have := slot_lt plan hk hw
      omega
    · rw [take_address hi hu, take_address hk hw] at he
      obtain ⟨e,rfl⟩ := slot_inj plan (prev_lt hi) (prev_lt hk) hu hw (Nat.add_left_cancel he)
      have := congrArg (next s) e
      rw [next_prev hi, next_prev hk] at this
      rw [this]
  rw [← map_map]
  refine ⟨distinct.map_on ?_, ?_⟩
  · exact fun _ h _ h' => inj_on_of_nodup_map ends.nodup (bound h) (bound h')
  · intro w hw
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hw
    exact ends.mem (mem_map.mpr ⟨_, bound hq, rfl⟩)

#print axioms private_ends

private def sendFlag (M : ℕ) (d : ℕ → ℕ) (r q : ℕ) :=
  decide (q % M < sends (d (q / M)) M r)

private def exchangeRound (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) (r : ℕ) : Batch p :=
  ⟨s * M, y ∘ address s t M j, sendFlag M d r, private_ends plan hm ends⟩

private def schedule (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) (R : ℕ) :=
  (range R).map (exchangeRound plan hm ends)

private theorem round_costs (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) (r : ℕ)
    {i u : ℕ} (hi : i < s) (hu : u < M) :
    let e := exchangeRound plan hm ends r
    e.cost (y (j i + u)) = (if u < sends (d i) M r then 6 else 8) ∧
    e.cost (y (t + (j i + u))) = (if u < sends (d (i+1)) M r then 10 else 8) := by
  let e := exchangeRound plan hm ends r
  have ha := (e.spec.swap _ (rank_lt hi hu)).2.2.1
  have hb := (e.spec.swap _ (rank_lt (next_lt hi) hu)).2.2.2
  have hd : d (next s i) = d (i + 1) := by
    unfold next
    split
    · rename_i he
      rw [he, plan.startFree, plan.endFree]
    · rfl
  simp only [e, exchangeRound, Function.comp_def, give_address hi hu,
    take_address (next_lt hi) hu, prev_next hi, sendFlag, rank_mod _ hu, rank_div _ hu, hd,
    decide_eq_true_eq] at ha hb
  exact ⟨ha, hb⟩

private theorem total_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i, i < n → f i = g i) :
    total f n = total g n :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

private theorem total_add (f g : ℕ → ℕ) (n : ℕ) :
    total (fun i => f i + g i) n = total f n + total g n :=
  Finset.sum_add_distrib

private theorem total_const (u n : ℕ) : total (fun _ => u) n = n * u := by
  simp [total]

private theorem total_cost (n z : ℕ) :
    total (fun i => if i < z then 6 else 8) n + 2 * min n z = n * 8 ∧
    total (fun i => if i < z then 10 else 8) n = n * 8 + 2 * min n z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, step]
    split <;> omega

private theorem round_sum (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) (r : ℕ)
    {i : ℕ} (hi : i < s) :
    let e := exchangeRound plan hm ends r
    total (fun u => e.cost (y (j i + u))) M + 2 * sends (d i) M r = M * 8 ∧
    total (fun u => e.cost (y (t + (j i + u)))) M = M * 8 + 2 * sends (d (i+1)) M r := by
  dsimp only
  rw [total_congr (fun _ hu => (round_costs plan hm ends r hi hu).1),
    total_congr (fun _ hu => (round_costs plan hm ends r hi hu).2)]
  have ha := (total_cost M (sends (d i) M r)).1
  have hb := (total_cost M (sends (d (i+1)) M r)).2
  rw [min_eq_right (sends_le _ _ _)] at ha hb
  exact ⟨ha, hb⟩

private theorem credit_succ (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) (r u : ℕ) :
    Batch.credit (schedule plan hm ends (r + 1)) u =
      Batch.credit (schedule plan hm ends r) u + (exchangeRound plan hm ends r).cost u := by
  simp only [Batch.credit, schedule, range_succ, map_append, map_singleton, sum_append,
    sum_singleton]

private theorem schedule_sum (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) (R : ℕ)
    {i : ℕ} (hi : i < s) :
    let cost := Batch.credit (schedule plan hm ends R)
    total (fun u => cost (y (j i + u))) M + 2 * total (sends (d i) M) R = M * (8 * R) ∧
    total (fun u => cost (y (t + (j i + u)))) M =
      M * (8 * R) + 2 * total (sends (d (i+1)) M) R := by
  induction R with
  | zero => simp [Batch.credit, schedule, total_const]
  | succ r ih =>
    dsimp only at ih ⊢
    have := round_sum plan hm ends r hi
    dsimp only at this
    simp only [credit_succ, total_add, step (sends _ M) r, Nat.mul_succ 8, Nat.mul_add M]
    omega

/-- The selected ends are from M private packets at each connection. -/
def Selected (s t M : ℕ) (j y : ℕ → ℕ) (z : ℕ) : Prop :=
  ∃ i u, i < s ∧ u < M ∧ (z = y (j i + u) ∨ z = y (t + (j i + u)))

private theorem credit_rest (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) (R : ℕ)
    {z : ℕ} (hz : z < p) (h : ¬Selected s t M j y z) :
    Batch.credit (schedule plan hm ends R) z = 8 * R := by
  induction R with
  | zero => rfl
  | succ r ih =>
    rw [credit_succ, ih, Nat.mul_succ]
    have hn : z ∉ (range (2 * (s * M))).map (y ∘ address s t M j) := by
      intro he
      obtain ⟨q,hq,rfl⟩ := mem_map.mp he
      obtain ⟨i,u,hi,hu,h' | h'⟩ := address_cases hm (mem_range.mp hq)
      · exact h ⟨i,u,hi,hu,Or.inl (by rw [Function.comp_apply, h', give_address hi hu])⟩
      · exact h ⟨prev s i,u,prev_lt hi,hu,Or.inr (by rw [Function.comp_apply, h', take_address hi hu])⟩
    rw [((exchangeRound plan hm ends r).spec.rest _ hz hn).2]

#print axioms schedule_sum

/-- The actual added lengths are recorded on the original marks. Each
selected end has already been budgeted for 2P edges in its packet. -/
structure Adjusted (p P s t M : ℕ) (a b j y len : ℕ → ℕ) : Prop where
  fixed : ∀ z, z < p → ¬Selected s t M j y z → len z = 2 * P
  exact_length : ∀ i, i < s →
    2 * (total b (j (i+1)) - total b (j i)) +
      total (fun u => len (y (j i + u)) + len (y (t + (j i + u)))) M =
    2 * a i + M * (4 * P)

private theorem adjusted (plan : Plan a b s t H M j d) (hm : 0 < M)
    {y : ℕ → ℕ} (ends : Inside 0 p ((range (2 * t)).map y)) {R : ℕ}
    (enough : H ≤ R * M) (D : ℕ) :
    Adjusted p (4 * R + D) s t M a b j y
      (fun z => Batch.credit (schedule plan hm ends R) z + 2 * D) := by
  constructor
  · intro z hz h
    rw [credit_rest plan hm ends R hz h]
    omega
  · intro i hi
    have hg := schedule_sum plan hm ends R hi
    have hs := all_sent plan enough i hi
    dsimp only at hg
    rw [total_add, total_add, total_add, total_const]
    rw [show 4 * (4 * R + D) = (8 * R + 2 * D) + (8 * R + 2 * D) by omega,
      Nat.mul_add M, Nat.mul_add M]
    omega

/-- Conditions for the packet adjustment in a given opening. R counts
transfer rounds and D counts additional permutation passes. -/
def PacketGrowth : Prop :=
  ∃ K N L : ℕ, 0 < K ∧ ∀ v, N ≤ v → v % 2 = 1 →
    ∀ {s t H M R D : ℕ} {a b j d y : ℕ → ℕ}, Plan a b s t H M j d →
    0 < M → K * (s * M) ≤ 3 * v → H ≤ R * M → L ≤ D →
    Inside 0 (3 * v) ((range (2 * t)).map y) →
    ∀ σ : ℕ → ℕ, ((range (3 * v)).map σ).Perm (range (3 * v)) →
    ∃ qs len, Acts (3 * v) ((3 * v - 1) / 2) (4 * R + D) qs σ len ∧
      Adjusted (3 * v) (4 * R + D) s t M a b j y len

theorem packet_growth (intervals : IntervalPrinciple) : PacketGrowth := by
  obtain ⟨K,N,L,hk,grow⟩ := scheduled_of_intervals intervals
  refine ⟨K,N,L,hk,?_⟩
  intro v hv ho s t H M R D a b j d y plan hm small enough hd ends σ hp
  let bs := schedule plan hm ends R
  have hc : ∀ c ∈ bs, K * c.m ≤ 3 * v := by
    intro c h
    obtain ⟨r, _, rfl⟩ := mem_map.mp h
    exact small
  obtain ⟨qs, act⟩ := grow v hv ho bs hc D hd σ hp
  rw [show bs.length = R by simp [bs, schedule]] at act
  exact ⟨qs, _, act, adjusted plan hm ends enough D⟩

#print axioms packet_growth

end Cut.Transfers
