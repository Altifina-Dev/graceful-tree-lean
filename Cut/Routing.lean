import Cut.ExchangeLift

/-!
Arbitrary disjoint pairs, Section 8. We use the interval matching lemma
on each of the two matchings after deleting the prescribed triples.
The only parameter of that lemma needed here is the number of omissions.
-/

namespace Cut.Exchange

open List

/-- Distinct entries from the interval starting at b with length n. -/
structure Inside (b n : ℕ) (as : List ℕ) : Prop where
  nodup : as.Nodup
  mem : as ⊆ interval b n

theorem mem_interval_iff {b n i : ℕ} : i ∈ interval b n ↔ b ≤ i ∧ i < b + n := by
  rw [interval, mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    omega
  · intro h
    exact ⟨i - b, mem_range.mpr (by omega), by omega⟩

theorem interval_nodup (b n : ℕ) : (interval b n).Nodup :=
  nodup_range.map (fun _ _ h => Nat.add_left_cancel h)

theorem Inside.complement {b n : ℕ} {as : List ℕ} (h : Inside b n as) :
    ∃ a, Inside b n a ∧ (interval b n).Perm (as ++ a) ∧
      (∀ i ∈ a, i ∉ as) ∧ as.length + a.length = n := by
  obtain ⟨s, hp, hs⟩ := subperm_of_subset h.nodup h.mem
  obtain ⟨a, ha⟩ := hs.exists_perm_append
  have he := ha.trans (hp.append_right a)
  obtain ⟨_, hn, hd⟩ := nodup_append.mp (he.nodup (interval_nodup b n))
  refine ⟨a, ⟨hn, ?_⟩, he, ?_, ?_⟩
  · intro i hi
    exact he.symm.subset (mem_append_right _ hi)
  · exact fun i hi hi' => hd i hi' i hi rfl
  · simpa only [interval, length_map, length_range, length_append] using he.length_eq.symm

/-- Matching three intervals in translated coordinates. For p = 2r + 1,
the centered entries of a triple are x-r, y-r, 2r-s. They sum to zero
precisely when x+y=s. The lists may have up to cap omissions each. -/
def MatchIntervals (p r cap : ℕ) : Prop :=
  ∀ a b c, Inside 0 p a → Inside 0 p b → Inside r p c →
    a.length = b.length → a.length = c.length → p ≤ a.length + cap →
    a.sum + b.sum = c.sum →
    ∃ w : ℕ → ℕ, (a.map w).Perm b ∧ (a.map (fun x => x + w x)).Perm c

/-- An admissible matching from one whole block to the other. -/
structure Admissible (p r : ℕ) (w : ℕ → ℕ) : Prop where
  perm : ((range p).map w).Perm (range p)
  sums : ((range p).map (fun i => i + w i)).Perm (interval r p)

private theorem add_sums (a b : List ℕ) : (a ++ b).sum = a.sum + b.sum := by
  induction a <;> simp [*, Nat.add_assoc]

private theorem sum_pair (a : List ℕ) (x y : ℕ → ℕ) :
    (a.map (fun i => x i + y i)).sum = (a.map x).sum + (a.map y).sum := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [map_cons, sum_cons, ih]
    omega

private theorem full_sum {p r : ℕ} (hp : p = 2 * r + 1) :
    (range p).sum + (range p).sum = (interval r p).sum := by
  have h := (cyclic_sums r).sum_nat
  rw [← show width r = p from hp.symm]
  have e := sum_pair (range (width r)) id (shift r)
  rw [map_id, (shift_perm r).sum_nat] at e
  exact e.symm.trans h

/-- Fill in a prescribed injective partial map and keep a given map
on its complement. -/
private theorem patch_map {I a : List ℕ} {x : ℕ → ℕ}
    (hx : (I.map x).Nodup) (ha : ∀ i ∈ a, i ∉ I.map x)
    (y w : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, (∀ i ∈ I, f (x i) = y i) ∧ (∀ j ∈ a, f j = w j) := by
  have hex : ∀ j, ∃ k, (∀ i ∈ I, x i = j → k = y i) ∧ (j ∈ a → k = w j) := by
    intro j
    by_cases hj : j ∈ I.map x
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      refine ⟨y i, ?_, ?_⟩
      · intro t ht he
        exact congrArg y (inj_on_of_nodup_map hx hi ht he.symm)
      · intro h
        exact (ha _ h (mem_map.mpr ⟨i, hi, rfl⟩)).elim
    · exact ⟨w j, fun i hi he => (hj (mem_map.mpr ⟨i, hi, he⟩)).elim, fun _ => rfl⟩
  exact ⟨fun j => Classical.choose (hex j),
    fun i hi => (Classical.choose_spec (hex (x i))).1 i hi rfl,
    fun j hj => (Classical.choose_spec (hex j)).2 hj⟩

/-- Removing valid prescribed rows leaves equal lengths and the exact
total required by interval matching. -/
theorem extend_matching {p r cap : ℕ} {I : List ℕ} {x y : ℕ → ℕ}
    (hp : p = 2 * r + 1) (matchIt : MatchIntervals p r cap) (small : I.length ≤ cap)
    (hx : Inside 0 p (I.map x)) (hy : Inside 0 p (I.map y))
    (hs : Inside r p (I.map (fun i => x i + y i))) :
    ∃ f, Admissible p r f ∧ ∀ i ∈ I, f (x i) = y i := by
  obtain ⟨a, ha, ea, da, la⟩ := hx.complement
  obtain ⟨b, hb, eb, _, lb⟩ := hy.complement
  obtain ⟨c, hc, ec, _, lc⟩ := hs.complement
  rw [interval_zero] at ea eb
  rw [length_map] at la lb lc
  have total : a.sum + b.sum = c.sum := by
    have h := full_sum hp
    have ha' := ea.sum_nat
    have hb' := eb.sum_nat
    have hc' := ec.sum_nat
    rw [add_sums] at ha' hb'
    rw [add_sums, sum_pair] at hc'
    omega
  obtain ⟨w, hw, hw'⟩ := matchIt a b c ha hb hc (by omega) (by omega) (by omega) total
  obtain ⟨f, hf, hwf⟩ := patch_map hx.nodup da y w
  refine ⟨f, ⟨?_, ?_⟩, hf⟩
  · refine (ea.map f).trans (Perm.trans ?_ eb.symm)
    rw [map_append, map_map]
    exact (Perm.of_eq (map_congr_left hf)).append ((Perm.of_eq (map_congr_left hwf)).trans hw)
  · refine (ea.map _).trans (Perm.trans ?_ ec.symm)
    rw [map_append, map_map]
    refine Perm.append (Perm.of_eq (map_congr_left ?_))
      (Perm.trans (Perm.of_eq (map_congr_left ?_)) hw')
    · intro i hi
      exact congrArg (x i + ·) (hf i hi)
    · intro j hj
      exact congrArg (j + ·) (hwf j hj)

private theorem Inside.update {I : List ℕ} {f : ℕ → ℕ} {b n i : ℕ}
    (h : Inside b n (I.map f)) {g : ℕ → ℕ} (eq : ∀ j ∈ I, g j = f j)
    (fresh : g i ∉ I.map f) (lo : b ≤ g i) (hi : g i < b + n) :
    Inside b n ((i :: I).map g) := by
  rw [map_cons, map_congr_left eq]
  refine ⟨nodup_cons.mpr ⟨fresh, h.nodup⟩, ?_⟩
  intro u hu
  rcases mem_cons.mp hu with rfl | hu
  · exact mem_interval_iff.mpr ⟨lo, hi⟩
  · exact h.mem hu

private theorem avoid (b : ℕ) (bad : List ℕ) :
    ∃ j, b ≤ j ∧ j ≤ b + bad.length ∧ j ∉ bad := by
  by_contra hn
  have h : interval b (bad.length + 1) ⊆ bad := by
    intro j hj
    have := mem_interval_iff.mp hj
    by_contra hab
    exact hn ⟨j, by omega, by omega, hab⟩
  have hle := (subperm_of_subset (interval_nodup _ _) h).length_le
  rw [interval, length_map, length_range] at hle
  omega

private theorem avoid_sum {x y : ℕ} {l : List ℕ} (h : y ∉ l.map (· - x)) :
    x + y ∉ l := fun he => h (mem_map.mpr ⟨x + y, he, Nat.add_sub_cancel_left x y⟩)

/-- Each earlier row excludes at most three intermediate positions.
We keep the intermediate index on the opposite side of r from x. -/
theorem bridges {p r : ℕ} {x z : ℕ → ℕ} (hp : p = 2 * r + 1)
    (I : List ℕ) (hi : I.Nodup) (hs : 3 * I.length ≤ r)
    (hx : ∀ i ∈ I, x i < p)
    (hz : ∀ i ∈ I, 3 * I.length ≤ z i ∧ z i + 3 * I.length < p) :
    ∃ y : ℕ → ℕ, Inside 0 p (I.map y) ∧
      Inside r p (I.map (fun i => x i + y i)) ∧
      Inside r p (I.map (fun i => z i + y i)) := by
  induction I with
  | nil =>
    have empty (b : ℕ) : Inside b p [] := ⟨nodup_nil, by simp⟩
    exact ⟨id, empty 0, empty r, empty r⟩
  | cons i I ih =>
    obtain ⟨hi, hI⟩ := nodup_cons.mp hi
    rw [length_cons] at hs hz
    obtain ⟨hxi, hx⟩ := forall_mem_cons.mp hx
    obtain ⟨hzi, hz⟩ := forall_mem_cons.mp hz
    obtain ⟨y, hy, ha, hb⟩ := ih hI (by omega) hx (fun j hj => by have := hz j hj; omega)
    let bad := I.map y ++ (I.map (fun j => x j + y j)).map (· - x i) ++
      (I.map (fun j => z j + y j)).map (· - z i)
    let start := if x i ≤ r then r else r - 3 * I.length
    obtain ⟨k, hlo, hhi, hab⟩ := avoid start bad
    have hlen : bad.length = 3 * I.length := by
      simp only [bad, length_append, length_map]
      omega
    rw [hlen] at hhi
    simp only [bad, mem_append, not_or] at hab
    have bounds : k < p ∧ (r ≤ x i + k ∧ x i + k < r + p) ∧
        (r ≤ z i + k ∧ z i + k < r + p) := by
      unfold start at hlo hhi
      split at hlo <;> split at hhi <;> omega
    let y' := fun j => if i = j then k else y j
    have he : y' i = k := if_pos rfl
    have ht (j) (hj : j ∈ I) : y' j = y j := if_neg (by rintro rfl; contradiction)
    refine ⟨y', hy.update ht ?_ (Nat.zero_le _) ?_, ha.update ?_ ?_ ?_ ?_, hb.update ?_ ?_ ?_ ?_⟩
    · rw [he]
      exact hab.1.1
    · rw [he, Nat.zero_add]
      exact bounds.1
    · exact fun j hj => congrArg (x j + ·) (ht j hj)
    · rw [he]
      exact avoid_sum hab.1.2
    · rw [he]
      exact bounds.2.1.1
    · rw [he]
      exact bounds.2.1.2
    · exact fun j hj => congrArg (z j + ·) (ht j hj)
    · rw [he]
      exact avoid_sum hab.2
    · rw [he]
      exact bounds.2.2.1
    · rw [he]
      exact bounds.2.2.2

/-- Position a sparse prescribed list of old marks at any distinct target
indices with the stated margin. -/
theorem position {p r cap : ℕ} {x z : ℕ → ℕ} {I : List ℕ}
    (hp : p = 2 * r + 1) (matchIt : MatchIntervals p r cap)
    (hc : I.length ≤ cap) (hs : 3 * I.length ≤ r)
    (hx : Inside 0 p (I.map x)) (hz : (I.map z).Nodup)
    (room : ∀ i ∈ I, 3 * I.length ≤ z i ∧ z i + 3 * I.length < p) :
    ∃ f g, Routing p r f g ∧ ∀ i ∈ I, f (z i) = x i := by
  have hx' (i) (hi : i ∈ I) : x i < p := by
    have := (mem_interval_iff.mp (hx.mem (mem_map.mpr ⟨i, hi, rfl⟩))).2
    omega
  have hz' : Inside 0 p (I.map z) := by
    refine ⟨hz, ?_⟩
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
    have := room i hi
    exact mem_interval_iff.mpr ⟨Nat.zero_le _, by omega⟩
  obtain ⟨y, hy, hxy, hzy⟩ := bridges hp I (Nodup.of_map _ hx.nodup) hs hx' room
  have hyx : Inside r p (I.map (fun i => y i + x i)) := by
    simpa only [Nat.add_comm] using hxy
  obtain ⟨g, hg, heg⟩ := extend_matching hp matchIt hc hz' hy hzy
  obtain ⟨w, hw, hew⟩ := extend_matching hp matchIt hc hy hx hyx
  refine ⟨w ∘ g, g, ⟨?_, hg.perm, ?_, hg.sums⟩, ?_⟩
  · simpa only [map_map] using (hg.perm.map w).trans hw.perm
  · have h := (hg.perm.map (fun j => j + w j)).trans hw.sums
    simpa only [map_map, Function.comp_def, Nat.add_comm] using h
  · intro i hi
    rw [Function.comp_apply, heg i hi, hew i hi]

#print axioms position

/-- Order the m pairs so their two entries have indices i and m+i.
The first entry gives two edges to the second when transfer i is true.
One can reverse the order of either pair independently. -/
structure PairMoves (p m : ℕ) (x : ℕ → ℕ) (transfer : ℕ → Bool) (σ len : ℕ → ℕ) : Prop where
  swap : ∀ i, i < m →
    σ (x i) = x (m + i) ∧ σ (x (m + i)) = x i ∧
    len (x i) = (if transfer i then 6 else 8) ∧
    len (x (m + i)) = (if transfer i then 10 else 8)
  rest : ∀ u, u < p → u ∉ (range (2 * m)).map x → σ u = u ∧ len u = 8

private def place (v m i : ℕ) :=
  if i < m then v / 2 + i else v + (v / 2 + (i - m))

theorem place_pairs {v m cap : ℕ} {x : ℕ → ℕ}
    (hv : v % 2 = 1) (hm : 14 * m ≤ v) (hc : 2 * m ≤ cap)
    (matchIt : MatchIntervals (3 * v) ((3 * v - 1) / 2) cap)
    (hx : Inside 0 (3 * v) ((range (2 * m)).map x)) :
    ∃ f g, Routing (3 * v) ((3 * v - 1) / 2) f g ∧
      ∀ i, i < m → f (v / 2 + i) = x i ∧ f (v + (v / 2 + i)) = x (m + i) := by
  have hn : ((range (2 * m)).map (place v m)).Nodup := by
    refine Nodup.map_on ?_ nodup_range
    simp only [mem_range]
    intro i hi j hj
    unfold place
    split <;> split <;> omega
  have hr : ∀ i ∈ range (2 * m), 3 * (range (2 * m)).length ≤ place v m i ∧
      place v m i + 3 * (range (2 * m)).length < 3 * v := by
    simp only [mem_range, length_range]
    intro i hi
    unfold place
    split <;> omega
  obtain ⟨f, g, route, he⟩ := position (by omega) matchIt (by rwa [length_range])
    (by rw [length_range]; omega) hx hn hr
  refine ⟨f, g, route, ?_⟩
  intro i hi
  constructor
  · simpa only [place, if_pos hi] using he i (mem_range.mpr (by omega))
  · simpa only [place, if_neg (show ¬m + i < m by omega), Nat.add_sub_cancel_left] using
      he (m + i) (mem_range.mpr (by omega))

private def switches (v m : ℕ) (transfer : ℕ → Bool) (t : ℕ) : Choice :=
  if v / 2 ≤ t ∧ t < v / 2 + m then
    if transfer (t - v / 2) then .transfer else .exchange
  else .keep

/-- Arbitrary disjoint pairs, with any independent choice of transfers.
This requires only matching the three nearly full intervals. -/
theorem arbitrary_pairs {v m cap : ℕ} {x : ℕ → ℕ}
    (hv : v % 2 = 1) (hm : 14 * m ≤ v) (hc : 2 * m ≤ cap)
    (matchIt : MatchIntervals (3 * v) ((3 * v - 1) / 2) cap)
    (hx : Inside 0 (3 * v) ((range (2 * m)).map x)) (transfer : ℕ → Bool) :
    ∃ ps σ len, Acts (3 * v) ((3 * v - 1) / 2) 4 ps σ len ∧
      PairMoves (3 * v) m x transfer σ len := by
  obtain ⟨f, g, route, he⟩ := place_pairs hv hm hc matchIt hx
  obtain ⟨ps, σ, len, act, moves⟩ := fourPass_moves hv (switches v m transfer) route
  refine ⟨ps, σ, len, act, ?_, ?_⟩
  · intro i hi
    have hs : switches v m transfer (v / 2 + i) =
        if transfer i then .transfer else .exchange := by
      rw [switches, if_pos (by omega), Nat.add_sub_cancel_left]
    have hn : switches v m transfer (v / 2 + i) ≠ .keep := by rw [hs]; split <;> decide
    have h := moves.swap (v / 2 + i) (by omega) hn
    rw [(he i hi).1, (he i hi).2, hs] at h
    cases t : transfer i <;> simpa [t] using h
  · intro u hu ho
    apply moves.rest u hu
    intro t ht hn
    have h : v / 2 ≤ t ∧ t < v / 2 + m := by
      by_contra hn'
      exact hn (if_neg hn')
    obtain ⟨a, b⟩ := he (t - v / 2) (by omega)
    rw [show v / 2 + (t - v / 2) = t by omega] at a b
    rw [a, b]
    constructor
    · exact fun eq => ho (mem_map.mpr ⟨_, mem_range.mpr (by omega), eq.symm⟩)
    · exact fun eq => ho (mem_map.mpr ⟨_, mem_range.mpr (by omega), eq.symm⟩)

#print axioms arbitrary_pairs

/-- The centered statement has three subsets of the same integer interval.
Each list is duplicate free, and the third entry of each row is determined
by the first two. -/
def Centered (r : ℕ) (a : List ℤ) : Prop :=
  a.Nodup ∧ ∀ j ∈ a, -(r : ℤ) ≤ j ∧ j ≤ (r : ℤ)

def MatchCentered (r cap : ℕ) : Prop :=
  ∀ a b c, Centered r a → Centered r b → Centered r c →
    a.length = b.length → a.length = c.length → 2 * r + 1 ≤ a.length + cap →
    a.sum + b.sum + c.sum = 0 →
    ∃ w : ℤ → ℤ, (a.map w).Perm b ∧ (a.map (fun x => -(x + w x))).Perm c

private def center (r i : ℕ) : ℤ := (i : ℤ) - r

private def negated (r i : ℕ) : ℤ := 2 * (r : ℤ) - i

private theorem centered_of_inside {a : List ℕ} {p r : ℕ}
    (hp : p = 2 * r + 1) (ha : Inside 0 p a) :
    Centered r (a.map (center r)) := by
  refine ⟨ha.nodup.map ?_, ?_⟩
  · intro i j h
    unfold center at h
    omega
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    have := mem_interval_iff.mp (ha.mem hi)
    unfold center
    omega

private theorem centered_of_sum {c : List ℕ} {p r : ℕ}
    (hp : p = 2 * r + 1) (hc : Inside r p c) :
    Centered r (c.map (negated r)) := by
  refine ⟨hc.nodup.map ?_, ?_⟩
  · intro i j h
    unfold negated at h
    omega
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    have := mem_interval_iff.mp (hc.mem hi)
    unfold negated
    omega

private theorem centered_total (a : List ℕ) (r : ℕ) :
    (a.map (center r)).sum + (↑(a.length * r) : ℤ) = a.sum := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [map_cons, sum_cons, length_cons, Nat.succ_mul, sum_cons, center]
    omega

private theorem negated_total (c : List ℕ) (r : ℕ) :
    (c.map (negated r)).sum + (c.sum : ℤ) = 2 * (↑(c.length * r) : ℤ) := by
  induction c with
  | nil => simp
  | cons i c ih =>
    rw [map_cons, sum_cons, length_cons, Nat.succ_mul, sum_cons, negated]
    omega

theorem MatchCentered.translate {r p cap : ℕ} (matchIt : MatchCentered r cap)
    (hp : p = 2 * r + 1) : MatchIntervals p r cap := by
  intro a b c ha hb hc hab hac hs total
  have bal : (a.map (center r)).sum + (b.map (center r)).sum + (c.map (negated r)).sum = 0 := by
    have hx := centered_total a r
    have hy := centered_total b r
    have hz := negated_total c r
    rw [← hab] at hy
    rw [← hac] at hz
    omega
  obtain ⟨w, hw, hw'⟩ := matchIt _ _ _ (centered_of_inside hp ha) (centered_of_inside hp hb)
    (centered_of_sum hp hc) (by rwa [length_map, length_map]) (by rwa [length_map, length_map])
    (by rwa [length_map, ← hp]) bal
  let f := fun i => (w (center r i) + r).toNat
  refine ⟨f, ?_, ?_⟩
  · have h := hw.map (fun y : ℤ => (y + r).toNat)
    simp only [map_map, Function.comp_def, center, Int.sub_add_cancel, Int.toNat_natCast] at h
    exact h.trans (Perm.of_eq (map_id b))
  · have h := hw'.map (fun z => (2 * (r : ℤ) - z).toNat)
    rw [map_map, map_map, map_map] at h
    refine Perm.trans (Perm.of_eq ?_) (h.trans (Perm.of_eq ?_))
    · apply map_congr_left
      intro i hi
      have hm := hw.subset (mem_map.mpr ⟨center r i, mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩)
      obtain ⟨j, _, hj⟩ := mem_map.mp hm
      simp only [Function.comp_def, f]
      rw [← hj]
      unfold center
      omega
    · conv_rhs => rw [← map_id c]
      apply map_congr_left
      intro i _
      simp only [Function.comp_def, negated, id_eq]
      omega

/-- Uniform interval matching with an absolute omission fraction. -/
def IntervalPrinciple : Prop :=
  ∃ D N : ℕ, 0 < D ∧ ∀ r, N ≤ r → MatchCentered r (r / D)

/-- The four-pass exchange lemma for a fixed positive fraction of the
marks of every sufficiently large admissible width. -/
def Growth : Prop :=
  ∃ K N : ℕ, 0 < K ∧ ∀ v, N ≤ v → v % 2 = 1 →
    ∀ m, K * m ≤ 3 * v → ∀ x : ℕ → ℕ, Inside 0 (3 * v) ((range (2 * m)).map x) →
    ∀ transfer : ℕ → Bool, ∃ ps σ len,
      Acts (3 * v) ((3 * v - 1) / 2) 4 ps σ len ∧ PairMoves (3 * v) m x transfer σ len

theorem growth_of_intervals (h : IntervalPrinciple) : Growth := by
  obtain ⟨D, N, hD, matchIt⟩ := h
  refine ⟨42 + 6 * D, N, by omega, ?_⟩
  intro v hv ho m hm x hx transfer
  let r := (3 * v - 1) / 2
  have hr : 3 * v = 2 * r + 1 := by unfold r; omega
  have hi := (matchIt r (by omega)).translate hr
  rw [Nat.add_mul, Nat.mul_assoc 6] at hm
  have hc : 2 * m ≤ r / D := by
    rw [Nat.le_div_iff_mul_le hD, Nat.mul_assoc 2, Nat.mul_comm m D]
    omega
  exact arbitrary_pairs ho (by omega) hc hi hx transfer

#print axioms growth_of_intervals

/-! Successive rounds. A new path begins at the old endpoint.
Only the X coordinates after its initial mark are new. -/

namespace Path

def after : Path → List ℕ
  | stop _ => []
  | step _ _ q => q.xs

theorem xs_eq (q : Path) : q.xs = q.first :: q.after := by cases q <;> rfl

theorem after_rename (f g : ℕ → ℕ) (q : Path) :
    (q.rename f g).after = q.after.map f := by
  cases q <;> simp [rename, after]

def follow : Path → Path → Path
  | stop _, w => w
  | step x y q, w => step x y (q.follow w)

theorem first_follow {q w : Path} (h : q.last = w.first) :
    (q.follow w).first = q.first := by
  cases q with
  | stop x => exact h.symm
  | step => rfl

theorem last_follow (q w : Path) : (q.follow w).last = w.last := by
  induction q <;> simp only [follow, last, *]

theorem xs_follow {q w : Path} (h : q.last = w.first) :
    (q.follow w).xs = q.xs ++ w.after := by
  induction q with
  | stop x => exact (xs_eq w).trans (congrArg (· :: w.after) h.symm)
  | step x y q ih =>
    simp only [follow, xs, ih h, cons_append]

theorem ys_follow (q w : Path) : (q.follow w).ys = q.ys ++ w.ys := by
  induction q <;> simp only [follow, ys, nil_append, cons_append, *]

theorem edges_follow {q w : Path} (h : q.last = w.first) :
    (q.follow w).edges = q.edges ++ w.edges := by
  induction q with
  | stop x => rfl
  | step x y q ih =>
    change q.last = w.first at h
    simp only [follow, edges, first_follow h, ih h, cons_append]

theorem sums_follow {q w : Path} (h : q.last = w.first) :
    (q.follow w).sums = q.sums ++ w.sums := by
  rw [sums, edges_follow h, map_append]
  rfl

end Path

theorem Cover.new_xs {p r d : ℕ} {ps : List Path} (h : Cover p r d ps) :
    (ps.flatMap Path.after).Perm (interval p (d * p)) := by
  have he : ps.flatMap (fun q => q.first :: q.after) = ps.flatMap Path.xs :=
    flatMap_congr (fun q _ => (Path.xs_eq q).symm)
  have hz := map_append_flatMap_perm ps Path.first Path.after
  rw [he] at hz
  have hx := (h.starts.symm.append_right _).trans (hz.trans h.xs)
  rw [show (d + 1) * p = p + d * p by rw [Nat.succ_mul, Nat.add_comm], range_add] at hx
  exact (perm_append_left_iff _).mp hx

theorem Cover.by_mark {p r d : ℕ} {ps : List Path} (h : Cover p r d ps) :
    ∃ mark : ℕ → Path, ((range p).map mark).Perm ps ∧
      ∀ i, i < p → mark i ∈ ps ∧ (mark i).first = i := by
  have he : ∀ i, ∃ q : Path, i < p → q ∈ ps ∧ q.first = i := by
    intro i
    by_cases hi : i < p
    · obtain ⟨q, hq, eq⟩ := mem_map.mp (h.starts.symm.subset (mem_range.mpr hi))
      exact ⟨q, fun _ => ⟨hq, eq⟩⟩
    · exact ⟨.stop i, fun hh => (hi hh).elim⟩
  let mark := fun i => Classical.choose (he i)
  refine ⟨mark, ?_, fun i => Classical.choose_spec (he i)⟩
  refine (h.starts.symm.map mark).trans (Perm.of_eq ?_)
  rw [map_map]
  conv_rhs => rw [← map_id ps]
  apply map_congr_left
  intro q hq
  have hi := mem_range.mp (h.starts.subset (mem_map.mpr ⟨q, hq, rfl⟩))
  obtain ⟨hm, eq⟩ := Classical.choose_spec (he q.first) hi
  exact inj_on_of_nodup_map (h.starts.symm.nodup nodup_range) hm hq eq

private theorem join_resources {ps ws : List Path} {next : Path → Path}
    {a b k n m : ℕ} {read write : Path → List ℕ} (h : (ps.map next).Perm ws)
    (hx : (ps.flatMap read).Perm (interval a n))
    (hy : (ws.flatMap write).Perm (interval b m))
    (hk : k + b = a + n) :
    (ps.flatMap (fun q => read q ++ (write (next q)).map (k + ·))).Perm
      (interval a (n + m)) := by
  have hz := ((h.flatMap_right write).trans hy).map (k + ·)
  rw [flatMap_map, map_flatMap] at hz
  rw [← interval_join]
  refine (flatMap_append_perm _ _ _).symm.trans (hx.append (hz.trans (Perm.of_eq ?_)))
  rw [interval, map_map, interval, ← hk]
  exact map_congr_left (fun i _ => (Nat.add_assoc k b i).symm)

/-- Concatenate two lists of paths by their intermediate marks. Every
second-round length is charged to the mark reached in the first round. -/
theorem Acts.compose {p r d e : ℕ} {ps ws : List Path} {σ τ len cost : ℕ → ℕ}
    (h : Acts p r d ps σ len) (g : Acts p r e ws τ cost) :
    ∃ ts, Acts p r (d + e) ts (τ ∘ σ) (fun i => len i + cost (σ i)) := by
  obtain ⟨mark, hm, mark_spec⟩ := g.toCover.by_mark
  let next := fun q : Path => mark (σ q.first)
  let shiftW := fun q : Path => (next q).rename (d * p + ·) (d * p + ·)
  let cat := fun q => Path.follow q (shiftW q)
  have hn : (ps.map next).Perm ws := by
    simpa only [map_map, Function.comp_def] using
      (((h.starts.map σ).trans h.perm).map mark).trans hm
  have spec (q) (hq : q ∈ ps) : next q ∈ ws ∧ (next q).first = σ q.first := by
    have hi := h.starts.subset (mem_map.mpr ⟨q, hq, rfl⟩)
    exact mark_spec _ (mem_range.mp (h.perm.subset (mem_map.mpr ⟨_, hi, rfl⟩)))
  have meet (q) (hq : q ∈ ps) : q.last = (shiftW q).first := by
    rw [show (shiftW q).first = _ from Path.first_rename _ _ _, (spec q hq).2]
    exact (h.action q hq).1
  have first (q) (hq : q ∈ ps) : (cat q).first = q.first := Path.first_follow (meet q hq)
  have action (q) (hq : q ∈ ps) :
      (cat q).last = (d + e) * p + τ (σ q.first) ∧
      (cat q).edges.length = len q.first + cost (σ q.first) := by
    obtain ⟨hw, eq⟩ := spec q hq
    obtain ⟨hw₁, hw₂⟩ := g.action _ hw
    rw [eq] at hw₁ hw₂
    dsimp only [cat]
    rw [Path.last_follow, Path.edges_follow (meet q hq), length_append]
    simp only [shiftW, Path.last_rename, Path.length_rename, hw₁, hw₂, (h.action q hq).2,
      Nat.add_mul, Nat.add_assoc, and_self]
  have perm : ((range p).map (τ ∘ σ)).Perm (range p) := by
    rw [← map_map]
    exact (h.perm.map τ).trans g.perm
  refine ⟨ps.map cat, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, perm, ?_⟩⟩
  · rw [map_map]
    exact (Perm.of_eq (map_congr_left first)).trans h.starts
  · rw [map_map]
    have hp := ((h.starts.map (τ ∘ σ)).trans perm).map ((d + e) * p + ·)
    rw [map_map, map_map] at hp
    exact (Perm.of_eq (map_congr_left (fun q hq => (action q hq).1))).trans hp
  · have hx : (ps.flatMap Path.xs).Perm (interval 0 ((d + 1) * p)) := by
      rw [interval_zero]
      exact h.xs
    have hx' := join_resources (k := d * p) hn hx g.toCover.new_xs (by rw [Nat.succ_mul]; omega)
    rw [interval_zero, show (d + 1) * p + e * p = (d + e + 1) * p by
      rw [Nat.succ_mul, Nat.succ_mul, Nat.add_mul]; omega] at hx'
    rw [flatMap_map]
    refine Perm.trans (Perm.of_eq (flatMap_congr ?_)) hx'
    intro q hq
    dsimp only [cat]
    rw [Path.xs_follow (meet q hq), Path.after_rename]
  · have hy : (ps.flatMap Path.ys).Perm (interval 0 (d * p)) := by
      rw [interval_zero]
      exact h.ys
    have gy : (ws.flatMap Path.ys).Perm (interval 0 (e * p)) := by
      rw [interval_zero]
      exact g.ys
    have hy' := join_resources (k := d * p) hn hy gy (by omega)
    rw [interval_zero, ← Nat.add_mul] at hy'
    simpa only [cat, shiftW, flatMap_map, Path.ys_follow, Path.ys_rename] using hy'
  · have hs := join_resources (k := 2 * (d * p)) (a := r) (b := r)
      (n := 2 * d * p) (m := 2 * e * p) hn h.sums g.sums (by rw [Nat.mul_assoc]; omega)
    rw [show 2 * d * p + 2 * e * p = 2 * (d + e) * p by
      rw [Nat.mul_add, Nat.add_mul]] at hs
    rw [flatMap_map]
    refine Perm.trans (Perm.of_eq (flatMap_congr ?_)) hs
    intro q hq
    dsimp only [cat]
    rw [Path.sums_follow (meet q hq), Path.sums_translate]
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hw
    rw [first q hq]
    exact action q hq

#print axioms Acts.compose

theorem Acts.congr {p r d : ℕ} {ps : List Path} {σ τ len cost : ℕ → ℕ}
    (h : Acts p r d ps σ len) (he : ∀ i, i < p → σ i = τ i ∧ len i = cost i) :
    Acts p r d ps τ cost := by
  refine ⟨h.toCover, ?_, ?_⟩
  · refine (Perm.of_eq (map_congr_left ?_)).trans h.perm
    exact fun i hi => (he i (mem_range.mp hi)).1.symm
  · intro q hq
    have hi := mem_range.mp (h.starts.subset (mem_map.mpr ⟨q, hq, rfl⟩))
    rw [← (he _ hi).1, ← (he _ hi).2]
    exact h.action _ hq

theorem zero_pass (p r : ℕ) :
    Acts p r 0 ((range p).map Path.stop) id (fun _ => 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
  · simp [map_map, Function.comp_def, Path.first]
  · simp [map_map, Function.comp_def, Path.last]
  · rw [flatMap_map]
    change ((range p).flatMap (fun i => [id i])).Perm _
    rw [← map_eq_flatMap, map_id, Nat.one_mul]
  · simp [flatMap_map, Path.ys]
  · simp [flatMap_map, Path.sums, Path.edges]
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    simp [Path.first, Path.last, Path.edges]

private theorem pair_perm (l : List ℕ) (f g : ℕ → ℕ) :
    (l.flatMap (fun i => [f i, g i])).Perm (l.map f ++ l.map g) := by
  have h := map_append_flatMap_perm l f (fun i => [g i])
  rw [← map_eq_flatMap] at h
  exact h.symm

theorem one_pass {p r : ℕ} (hp : p = 2 * r + 1) :
    ∃ qs, Acts p r 1 qs id (fun _ => 2) := by
  let step := fun i => Path.step i (shift r i) (.stop (p + i))
  have hg := shift_perm r
  have hs := cyclic_sums r
  rw [show width r = p from hp.symm] at hg hs
  refine ⟨(range p).map step, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩⟩
  · simp [step, Function.comp_def, Path.first]
  · simp [step, Function.comp_def, Path.last]
  · rw [flatMap_map, show (1 + 1) * p = p + p by omega, range_add]
    have h := pair_perm (range p) id (p + ·)
    rw [map_id] at h
    exact h
  · rw [flatMap_map, Nat.one_mul]
    change ((range p).flatMap (fun i => [shift r i])).Perm _
    rw [← map_eq_flatMap]
    exact hg
  · rw [flatMap_map, show 2 * 1 * p = p + p by omega]
    have h := pair_perm (range p) (fun i => i + shift r i) (fun i => p + i + shift r i)
    have h' := hs.map (p + ·)
    rw [interval, map_map, map_map] at h'
    have hb : ((range p).map (fun i => p + i + shift r i)).Perm (interval (r + p) p) := by
      simpa only [Function.comp_def, interval, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using h'
    exact h.trans ((hs.append hb).trans (Perm.of_eq (interval_join r p p)))
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    simp [step, Path.last, Path.first, Path.edges]

theorem padding {p r : ℕ} (hp : p = 2 * r + 1) (d : ℕ) :
    ∃ ps, Acts p r d ps id (fun _ => 2 * d) := by
  induction d with
  | zero => exact ⟨_, zero_pass _ _⟩
  | succ d ih =>
    obtain ⟨ps, h⟩ := ih
    obtain ⟨qs, g⟩ := one_pass hp
    obtain ⟨ts, k⟩ := h.compose g
    exact ⟨ts, k.congr (fun _ _ => ⟨rfl, by omega⟩)⟩

#print axioms padding

/-- One simultaneous set of ordered disjoint pairs, always named by their
original marks. Distinct rounds may use the same marks. -/
structure Batch (p : ℕ) where
  m : ℕ
  x : ℕ → ℕ
  transfer : ℕ → Bool
  valid : Inside 0 p ((range (2 * m)).map x)

namespace Batch

variable {p : ℕ} (b : Batch p)

private noncomputable def index (u : ℕ) : ℕ := by
  classical
  exact if h : u ∈ (range (2 * b.m)).map b.x then
    Classical.choose (mem_map.mp h) else 2 * b.m

private theorem index_x {i : ℕ} (hi : i < 2 * b.m) : b.index (b.x i) = i := by
  have hm := mem_range.mpr hi
  have h : b.x i ∈ (range (2 * b.m)).map b.x := mem_map.mpr ⟨i, hm, rfl⟩
  rw [index, dif_pos h]
  obtain ⟨hj, he⟩ := Classical.choose_spec (mem_map.mp h)
  exact inj_on_of_nodup_map b.valid.nodup hj hm he

/-- Swap the two named ends of each pair. -/
noncomputable def move (u : ℕ) : ℕ :=
  if b.index u < b.m then b.x (b.m + b.index u)
  else if b.index u < 2 * b.m then b.x (b.index u - b.m)
  else u

/-- The actual number of additional edges gained by this end. -/
noncomputable def cost (u : ℕ) : ℕ :=
  if b.index u < b.m then (if b.transfer (b.index u) then 6 else 8)
  else if b.index u < 2 * b.m then (if b.transfer (b.index u - b.m) then 10 else 8)
  else 8

theorem spec : PairMoves p b.m b.x b.transfer b.move b.cost := by
  constructor
  · intro i hi
    have hi' : i < 2 * b.m := by omega
    have hm : b.m + i < 2 * b.m := by omega
    simp only [move, cost, index_x b hi', index_x b hm, if_pos hi, if_pos hm,
      if_neg (show ¬b.m + i < b.m by omega), Nat.add_sub_cancel_left, and_self]
  · intro u _ hu
    have h : b.index u = 2 * b.m := dif_neg hu
    simp [move, cost, h, show ¬2 * b.m < b.m by omega]

/-- Retarget each pair according to the current positions of its two ends. -/
theorem relocated {σ : ℕ → ℕ} (hp : ((range p).map σ).Perm (range p)) :
    Inside 0 p ((range (2 * b.m)).map (σ ∘ b.x)) := by
  rw [← map_map]
  have hx : (range (2 * b.m)).map b.x ⊆ range p := by
    simpa only [interval_zero] using b.valid.mem
  refine ⟨b.valid.nodup.map_on ?_, ?_⟩
  · intro u hu v hv eq
    exact inj_on_of_nodup_map (hp.symm.nodup nodup_range) (hx hu) (hx hv) eq
  · rw [interval_zero]
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
    exact hp.subset (mem_map.mpr ⟨i, hx hi, rfl⟩)

theorem relocated_action {σ τ len : ℕ → ℕ} (hp : ((range p).map σ).Perm (range p))
    (h : PairMoves p b.m (σ ∘ b.x) b.transfer τ len) {u : ℕ} (hu : u < p) :
    τ (σ u) = σ (b.move u) ∧ len (σ u) = b.cost u := by
  by_cases hx : u ∈ (range (2 * b.m)).map b.x
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    rw [mem_range] at hj
    by_cases hj' : j < b.m
    · obtain ⟨a, _, c, _⟩ := h.swap j hj'
      obtain ⟨d, _, e, _⟩ := b.spec.swap j hj'
      rw [d, e]
      exact ⟨a, c⟩
    · obtain ⟨_, a, _, c⟩ := h.swap (j - b.m) (by omega)
      obtain ⟨_, d, _, e⟩ := b.spec.swap (j - b.m) (by omega)
      rw [show b.m + (j - b.m) = j by omega] at a c d e
      rw [d, e]
      exact ⟨a, c⟩
  · have hs : σ u < p := mem_range.mp (hp.subset (mem_map.mpr ⟨u, mem_range.mpr hu, rfl⟩))
    obtain ⟨a, c⟩ := b.spec.rest u hu hx
    rw [a, c]
    apply h.rest _ hs
    intro hm
    rw [← map_map] at hm
    obtain ⟨i, hi, he⟩ := mem_map.mp hm
    have hv := b.valid.mem hi
    rw [interval_zero] at hv
    exact hx ((inj_on_of_nodup_map (hp.symm.nodup nodup_range) hv (mem_range.mpr hu) he) ▸ hi)

/-- Batches are listed most recent first. The endpoint reached by u is
the previous endpoint of the end with which u just exchanged places. -/
noncomputable def endpoint : List (Batch p) → ℕ → ℕ
  | [], u => u
  | c :: cs, u => endpoint cs (c.move u)

noncomputable def credit (bs : List (Batch p)) (u : ℕ) :=
  (bs.map (fun c => c.cost u)).sum

end Batch

/-- A fixed fraction of marks may participate in each of any number of
successive rounds. The choices use the original names in every round. -/
def Rounds : Prop :=
  ∃ K N : ℕ, 0 < K ∧ ∀ v, N ≤ v → v % 2 = 1 →
    ∀ bs : List (Batch (3 * v)), (∀ b ∈ bs, K * b.m ≤ 3 * v) →
      ∃ ps, Acts (3 * v) ((3 * v - 1) / 2) (4 * bs.length) ps
        (Batch.endpoint bs) (Batch.credit bs)

theorem rounds_of_growth (h : Growth) : Rounds := by
  obtain ⟨K, N, hk, grow⟩ := h
  refine ⟨K, N, hk, ?_⟩
  intro v hv ho bs
  induction bs with
  | nil =>
    intro _
    exact ⟨_, zero_pass _ _⟩
  | cons b bs ih =>
    intro hb
    obtain ⟨small, rest⟩ := forall_mem_cons.mp hb
    obtain ⟨ps, hp⟩ := ih rest
    obtain ⟨qs, τ, len, hq, act⟩ := grow v hv ho b.m small _ (b.relocated hp.perm) b.transfer
    obtain ⟨ts, ht⟩ := hp.compose hq
    rw [length_cons, Nat.mul_succ]
    refine ⟨ts, ht.congr ?_⟩
    intro u hu
    obtain ⟨endEq, costEq⟩ := b.relocated_action hp.perm act hu
    refine ⟨endEq, ?_⟩
    rw [costEq, Batch.credit, Batch.credit, map_cons, sum_cons, Nat.add_comm]

theorem rounds_of_intervals (h : IntervalPrinciple) : Rounds :=
  rounds_of_growth (growth_of_intervals h)

#print axioms rounds_of_intervals

/-! An arbitrary permutation is a product of two involutions. We remove
one element x at a time, keeping the right factor fixed at a specified
point. This lets us insert x again using a single transposition. -/

private def transposition (x y t : ℕ) := if t = x then y else if t = y then x else t

private theorem transposition_invol (x y : ℕ) : Function.Involutive (transposition x y) := by
  intro t
  by_cases hx : t = x
  · subst t
    by_cases h : y = x <;> simp [transposition, h]
  · by_cases hy : t = y <;> simp [transposition, hx, hy] at *

private theorem transposition_mem {s : List ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    {t : ℕ} (ht : t ∈ s) : transposition x y t ∈ s := by
  unfold transposition
  split <;> first | assumption | split <;> assumption

private theorem transposition_perm {s : List ℕ} (hs : s.Nodup) {x y : ℕ}
    (hx : x ∈ s) (hy : y ∈ s) : (s.map (transposition x y)).Perm s := by
  apply Subperm.perm_of_length_le _ (by simp)
  apply subperm_of_subset (hs.map (transposition_invol x y).injective)
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_map.mp hz
  exact transposition_mem hx hy ht

private theorem involution_with_swap {b : ℕ → ℕ} (hb : Function.Involutive b)
    {x y : ℕ} (hx : b x = x) (hy : b y = y) :
    Function.Involutive (transposition x y ∘ b) := by
  have comm (t) : b (transposition x y t) = transposition x y (b t) := by
    have e (u : ℕ) (hu : b u = u) : b t = u ↔ t = u :=
      ⟨fun h => hb.injective (h.trans hu.symm), fun h => h.symm ▸ hu⟩
    unfold transposition
    simp only [e x hx, e y hy]
    split <;> first | assumption | split <;> first | assumption | rfl
  intro t
  simp only [Function.comp_def, comm, hb t, transposition_invol x y t]

/-- Every permutation on a duplicate-free list is a product a ∘ b, with
both factors fixing every point outside the list and b fixing target. -/
theorem split_permutation (s : List ℕ) (hs : s.Nodup) (σ : ℕ → ℕ)
    (hσ : (s.map σ).Perm s) (target : ℕ) :
    ∃ a b : ℕ → ℕ, Function.Involutive a ∧ Function.Involutive b ∧
      (∀ i, i ∉ s → a i = i ∧ b i = i) ∧ b target = target ∧
      ∀ i ∈ s, σ i = a (b i) := by
  by_cases h0 : s = []
  · subst s
    exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
      rfl, fun _ h => (not_mem_nil h).elim⟩
  obtain ⟨u, hu⟩ := exists_mem_of_ne_nil s h0
  let x := if target ∈ s then target else u
  have hx : x ∈ s := by unfold x; split <;> assumption
  let y := σ x
  have hy : y ∈ s := hσ.subset (mem_map.mpr ⟨x, hx, rfl⟩)
  let sw := transposition x y
  let τ := sw ∘ σ
  have ht : (s.map τ).Perm s := by
    rw [show τ = sw ∘ σ from rfl, ← map_map]
    exact (hσ.map sw).trans (transposition_perm hs hx hy)
  have he : τ x = x := by
    change transposition x y y = x
    by_cases e : y = x <;> simp [transposition, e]
  have hr : ((s.erase x).map τ).Perm (s.erase x) := by
    have p := perm_cons_erase hx
    have h := (p.symm.map τ).trans (ht.trans p)
    rw [map_cons, he, perm_cons] at h
    exact h
  obtain ⟨a, b, ha, hb, out, byFix, agreement⟩ :=
    split_permutation (s.erase x) (hs.erase x) τ hr y
  obtain ⟨ax, bx⟩ := out x (by rw [hs.mem_erase_iff]; simp)
  have ht' (i) (hi : i ∈ s) : τ i = a (b i) := by
    by_cases e : i = x
    · rw [e, he, bx, ax]
    · exact agreement i (hs.mem_erase_iff.mpr ⟨e, hi⟩)
  have outer (i) (hi : i ∉ s) : (sw ∘ b) i = i ∧ (b ∘ a ∘ b) i = i := by
    obtain ⟨ha', hb'⟩ := out i (fun h => hi (mem_of_mem_erase h))
    have hix : i ≠ x := fun e => hi (e.symm ▸ hx)
    have hiy : i ≠ y := fun e => hi (e.symm ▸ hy)
    simp [sw, transposition, hix, hiy, hb', ha']
  refine ⟨sw ∘ b, b ∘ a ∘ b, involution_with_swap hb bx byFix, ?_, outer, ?_, ?_⟩
  · intro i
    simp only [Function.comp_def, show ∀ z, b (b z) = z from hb, show ∀ z, a (a z) = z from ha]
  · by_cases h : target ∈ s
    · rw [← show x = target from if_pos h]
      simp only [Function.comp_def, bx, ax]
    · exact (outer _ h).2
  · intro i hi
    simp only [Function.comp_def, show ∀ z, b (b z) = z from hb, ← ht' i hi]
    exact (transposition_invol x y (σ i)).symm
termination_by s.length
decreasing_by
  rw [length_erase_of_mem hx]
  have := length_pos_iff.mpr h0
  omega

#print axioms split_permutation

private def pairIndex (f : ℕ → ℕ) (l : List ℕ) (j : ℕ) :=
  if j < l.length then l[j]?.getD 0 else f (l[j - l.length]?.getD 0)

private theorem pairIndex_left (f : ℕ → ℕ) (l : List ℕ) {j : ℕ} (hj : j < l.length) :
    pairIndex f l j = l[j] := by
  simp [pairIndex, hj]

private theorem pairIndex_right (f : ℕ → ℕ) (l : List ℕ) {j : ℕ} (hj : j < l.length) :
    pairIndex f l (l.length + j) = f l[j] := by
  simp [pairIndex, show ¬l.length + j < l.length by omega, getElem?_eq_getElem hj]

private theorem pairIndex_map (f : ℕ → ℕ) (l : List ℕ) :
    (range (2 * l.length)).map (pairIndex f l) = l ++ l.map f := by
  rw [Nat.two_mul, range_add, map_append, map_map]
  congr 1
  · apply ext_getElem (by simp)
    intro j _ hj
    rw [getElem_map, getElem_range, pairIndex_left _ _ hj]
  · apply ext_getElem (by simp)
    intro j _ hj
    rw [length_map] at hj
    rw [getElem_map, getElem_range, Function.comp_apply, pairIndex_right _ _ hj, getElem_map]

/-- The involution restricted to the pairs with one endpoint in l. -/
private def restrictPairs (f : ℕ → ℕ) (l : List ℕ) (u : ℕ) :=
  if u ∈ l ++ l.map f then f u else u

private theorem no_transfer {p : ℕ} {l : List ℕ} {f σ len : ℕ → ℕ}
    (hf : Function.Involutive f)
    (hm : PairMoves p l.length (pairIndex f l) (fun _ => false) σ len) :
    ∀ i, i < p → σ i = restrictPairs f l i ∧ len i = 8 := by
  intro i hi
  unfold restrictPairs
  split
  · rename_i h
    rcases mem_append.mp h with h | h
    · obtain ⟨j, hj, rfl⟩ := mem_iff_getElem.mp h
      obtain ⟨a, _, b, _⟩ := hm.swap j hj
      rw [pairIndex_left _ _ hj, pairIndex_right _ _ hj] at a
      rw [pairIndex_left _ _ hj] at b
      exact ⟨a, b⟩
    · obtain ⟨k, hk, rfl⟩ := mem_map.mp h
      obtain ⟨j, hj, rfl⟩ := mem_iff_getElem.mp hk
      obtain ⟨_, a, _, b⟩ := hm.swap j hj
      rw [pairIndex_left _ _ hj, pairIndex_right _ _ hj] at a
      rw [pairIndex_right _ _ hj] at b
      rw [hf]
      exact ⟨a, b⟩
  · rename_i h
    exact hm.rest i hi (by rwa [pairIndex_map])

private theorem halves_perm (f : ℕ → ℕ) (a b : List ℕ) :
    ((a ++ a.map f) ++ (b ++ b.map f)).Perm ((a ++ b) ++ (a ++ b).map f) := by
  simp only [map_append, append_assoc]
  exact (perm_append_comm_assoc _ _ _).append_left _

private theorem restrict_join (f : ℕ → ℕ) (hf : Function.Involutive f) (a b : List ℕ)
    (hn : ((a ++ b) ++ (a ++ b).map f).Nodup) :
    (restrictPairs f b ∘ restrictPairs f a) = restrictPairs f (a ++ b) := by
  have hp := halves_perm f a b
  have hd := (nodup_append.mp (hp.symm.nodup hn)).2.2
  funext u
  have he : u ∈ (a ++ b) ++ (a ++ b).map f ↔ u ∈ a ++ a.map f ∨ u ∈ b ++ b.map f :=
    hp.symm.mem_iff.trans mem_append
  by_cases hu : u ∈ a ++ a.map f
  · have hfu : f u ∈ a ++ a.map f := by
      rcases mem_append.mp hu with hm | hm
      · exact mem_append_right _ (mem_map.mpr ⟨u, hm, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hm
        rw [hf]
        exact mem_append_left _ hi
    have hn' : f u ∉ b ++ b.map f := fun h => hd _ hfu _ h rfl
    simp only [Function.comp_def, restrictPairs]
    rw [if_pos hu, if_neg hn', if_pos (he.mpr (Or.inl hu))]
  · unfold restrictPairs
    simp only [Function.comp_def, he, hu, false_or, if_false]

private def ShortExchanges (p r B : ℕ) : Prop :=
  ∀ m, m ≤ B → ∀ x : ℕ → ℕ, Inside 0 p ((range (2 * m)).map x) →
    ∃ ps σ len, Acts p r 4 ps σ len ∧ PairMoves p m x (fun _ => false) σ len

private theorem pair_batches {p r B : ℕ} (grow : ShortExchanges p r B)
    {f : ℕ → ℕ} (hf : Function.Involutive f) (d : ℕ) (l : List ℕ)
    (hl : Inside 0 p (l ++ l.map f)) (le : l.length ≤ d * B) :
    ∃ ps, Acts p r (4 * d) ps (restrictPairs f l) (fun _ => 8 * d) := by
  induction d generalizing l with
  | zero =>
    have he : l = [] := eq_nil_of_length_eq_zero (by omega)
    subst l
    refine ⟨_, (zero_pass p r).congr ?_⟩
    intro u _
    simp [restrictPairs]
  | succ d ih =>
    let a := l.take B
    let b := l.drop B
    have he : a ++ b = l := take_append_drop _ _
    have ha : a.length ≤ B := by rw [show a = l.take B from rfl, length_take]; omega
    have hb : b.length ≤ d * B := by
      rw [Nat.succ_mul] at le
      dsimp only [b]
      rw [length_drop]
      omega
    have subset (s : List ℕ) (hs : s.Sublist l) : Inside 0 p (s ++ s.map f) := by
      have h := hs.append (hs.map f)
      exact ⟨hl.nodup.sublist h, h.subset.trans hl.mem⟩
    have hxa := subset a (take_sublist _ _)
    have hxb := subset b (drop_sublist _ _)
    have h' : Inside 0 p ((range (2 * a.length)).map (pairIndex f a)) := by
      rwa [pairIndex_map]
    obtain ⟨ps, σ, len, act, hm⟩ := grow a.length ha _ h'
    have hact := act.congr (no_transfer hf hm)
    obtain ⟨ws, hw⟩ := ih b hxb hb
    obtain ⟨ts, ht⟩ := hact.compose hw
    have hr := restrict_join f hf a b (by rw [he]; exact hl.nodup)
    rw [hr, he] at ht
    rw [Nat.mul_succ, Nat.add_comm (4 * d)]
    exact ⟨ts, ht.congr (fun _ _ => ⟨rfl, by omega⟩)⟩

private theorem realize_involution {p r B : ℕ} (grow : ShortExchanges p r B)
    {f : ℕ → ℕ} (hf : Function.Involutive f) (out : ∀ i, i ∉ range p → f i = i)
    (d : ℕ) (hd : p ≤ d * B) :
    ∃ ps, Acts p r (4 * d) ps f (fun _ => 8 * d) := by
  let l := (range p).filter (fun u => decide (u < f u))
  have hl (u) : u ∈ l ↔ u < p ∧ u < f u := by simp [l]
  have bound (u : ℕ) (hu : u < p) : f u < p := by
    by_contra hn
    have he := out (f u) (fun h => hn (mem_range.mp h))
    rw [hf] at he
    omega
  have hn : l.Nodup := nodup_range.filter _
  have valid : Inside 0 p (l ++ l.map f) := by
    refine ⟨nodup_append.mpr ⟨hn, hn.map hf.injective, ?_⟩, ?_⟩
    · intro u hu v hv e
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
      have h := ((hl u).mp hu).2
      rw [e, hf] at h
      have := ((hl i).mp hi).2
      omega
    · rw [interval_zero]
      intro u hu
      rcases mem_append.mp hu with hm | hm
      · exact mem_range.mpr ((hl u).mp hm).1
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hm
        exact mem_range.mpr (bound i ((hl i).mp hi).1)
  have hlen : l.length ≤ p := by
    have h := length_filter_le (fun u => decide (u < f u)) (range p)
    rwa [length_range] at h
  obtain ⟨ps, hp⟩ := pair_batches grow hf d l valid (hlen.trans hd)
  refine ⟨ps, hp.congr ?_⟩
  intro u hu
  refine ⟨?_, rfl⟩
  unfold restrictPairs
  split
  · rfl
  · rename_i h
    have he : ¬u < f u := fun h' => h (mem_append_left _ ((hl u).mpr ⟨hu, h'⟩))
    have he' : ¬f u < u := by
      intro h'
      have hm : f u ∈ l := (hl _).mpr ⟨bound _ hu, by rw [hf]; exact h'⟩
      exact h (mem_append_right _ (mem_map.mpr ⟨_, hm, hf u⟩))
    omega

/-- Every prescribed permutation with uniform gain, allowing any number
of passes above a fixed bound. -/
def AnyPermutation : Prop :=
  ∃ R N : ℕ, ∀ v, N ≤ v → v % 2 = 1 → ∀ d, R ≤ d →
    ∀ σ : ℕ → ℕ, ((range (3 * v)).map σ).Perm (range (3 * v)) →
      ∃ ps, Acts (3 * v) ((3 * v - 1) / 2) d ps σ (fun _ => 2 * d)

theorem permutations_of_growth (h : Growth) : AnyPermutation := by
  obtain ⟨K, N, hk, grow⟩ := h
  refine ⟨16 * K, N + K, ?_⟩
  intro v hv ho d hd σ hp
  let r := (3 * v - 1) / 2
  have hs : ShortExchanges (3 * v) r (3 * v / K) := by
    intro m hm x hx
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm] at hm
    exact grow v (by omega) ho m hm x hx (fun _ => false)
  have hsize : 3 * v ≤ 2 * K * (3 * v / K) := by
    have := Nat.div_add_mod (3 * v) K
    have := Nat.mod_lt (3 * v) hk
    rw [Nat.mul_assoc]
    omega
  obtain ⟨a, b, ha, hb, out, _, he⟩ := split_permutation _ nodup_range σ hp 0
  obtain ⟨ps, hps⟩ := realize_involution hs hb (fun _ hi => (out _ hi).2) _ hsize
  obtain ⟨qs, hqs⟩ := realize_involution hs ha (fun _ hi => (out _ hi).1) _ hsize
  obtain ⟨ws, hws⟩ := padding (p := 3 * v) (r := r) (by unfold r; omega) (d - 16 * K)
  obtain ⟨ts, hts⟩ := hps.compose hqs
  obtain ⟨us, hus⟩ := hts.compose hws
  rw [show 4 * (2 * K) + 4 * (2 * K) + (d - 16 * K) = d by omega] at hus
  exact ⟨us, hus.congr (fun u hu => ⟨(he _ (mem_range.mpr hu)).symm, by omega⟩)⟩

theorem permutations_of_intervals (h : IntervalPrinciple) : AnyPermutation :=
  permutations_of_growth (growth_of_intervals h)

#print axioms permutations_of_intervals

private theorem correct_perm {p : ℕ} {σ τ : ℕ → ℕ}
    (hs : ((range p).map σ).Perm (range p)) (ht : ((range p).map τ).Perm (range p)) :
    ∃ γ : ℕ → ℕ, ((range p).map γ).Perm (range p) ∧ ∀ u, u < p → γ (σ u) = τ u := by
  obtain ⟨γ, he, _⟩ := patch_map (a := []) (hs.symm.nodup nodup_range) (by simp) τ id
  refine ⟨γ, ?_, fun _ hu => he _ (mem_range.mpr hu)⟩
  refine (hs.symm.map γ).trans (Perm.trans (Perm.of_eq ?_) ht)
  rw [map_map]
  exact map_congr_left he

/-- In the transfer rounds, the ordered pairs always refer to the initial
marks. A final permutation sends each mark to any prescribed destination,
without changing the differences between the accumulated gains. -/
def ScheduledGrowth : Prop :=
  ∃ K N R : ℕ, 0 < K ∧ ∀ v, N ≤ v → v % 2 = 1 →
    ∀ bs : List (Batch (3 * v)), (∀ b ∈ bs, K * b.m ≤ 3 * v) →
    ∀ d, R ≤ d → ∀ σ : ℕ → ℕ, ((range (3 * v)).map σ).Perm (range (3 * v)) →
      ∃ ps, Acts (3 * v) ((3 * v - 1) / 2) (4 * bs.length + d) ps σ
        (fun u => Batch.credit bs u + 2 * d)

theorem scheduled_of_intervals (h : IntervalPrinciple) : ScheduledGrowth := by
  obtain ⟨K, M, hk, rounds⟩ := rounds_of_intervals h
  obtain ⟨R, N, perms⟩ := permutations_of_intervals h
  refine ⟨K, M + N, R, hk, ?_⟩
  intro v hv ho bs hbs d hd σ hp
  obtain ⟨ps, hps⟩ := rounds v (by omega) ho bs hbs
  obtain ⟨γ, hg, he⟩ := correct_perm hps.perm hp
  obtain ⟨qs, hqs⟩ := perms v (by omega) ho d hd γ hg
  obtain ⟨ts, ht⟩ := hps.compose hqs
  exact ⟨ts, ht.congr (fun _ hu => ⟨he _ hu, rfl⟩)⟩

/-- Shift the right-hand marks by k - 1. Subtracting the whole block
width gives precisely the join deficits from -k through k - 2. -/
theorem meeting {k p : ℕ} (hk : 0 < k) (hp : p = 2 * k - 1) :
    ∃ γ : ℕ → ℕ, ((range p).map γ).Perm (range p) ∧
      ((range p).map (fun i => (↑(i + γ i) : ℤ) - p)).Perm
        ((range p).map (fun i : ℕ => -(k : ℤ) + i)) := by
  have he : width (k - 1) = p := by unfold width; omega
  have hs := shift_perm (k - 1)
  have hc := cyclic_sums (k - 1)
  rw [he] at hs hc
  refine ⟨_, hs, ?_⟩
  have h := hc.map (fun t : ℕ => (t : ℤ) - p)
  rw [interval, map_map, map_map] at h
  refine h.trans (Perm.of_eq (map_congr_left ?_))
  intro i _
  simp only [Function.comp_def]
  omega

#print axioms scheduled_of_intervals
#print axioms meeting

end Cut.Exchange
