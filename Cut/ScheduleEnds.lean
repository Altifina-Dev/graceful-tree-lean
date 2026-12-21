import Cut.ScheduleTrace
import Cut.PrepareFree

/-! The two endpoints. The interlaced squares supply the initial
width up to the loss from the first d payments. At the final
boundary the counts of the entire free lists apply. -/

namespace Cut.Opening.Prepare.Schedule
open List

variable {U V k p n w d l s F z : ℕ} {px py pm : List ℕ} {es : List Edge}
    {Δ : ℤ}

private theorem cap_zero {t : ℕ} {xs : List ℕ} (h : ∀ i ∈ xs, t ≤ i) :
    capped t xs = 0 := by
  induction xs with
  | nil => simp [capped]
  | cons i xs ih =>
    have e : cap t i = 0 := by unfold cap; have := h i (by simp); omega
    change cap t i + capped t xs = 0
    rw [e, ih (fun j hj => h j (by simp [hj])),zero_add]

private theorem cap_gap {xs : List ℕ} {t : ℕ} (hd : xs.Nodup) (hs : range d ⊆ xs)
    (hg : ∀ i ∈ xs, i < d ∨ t ≤ i) : capped t xs = capped t (range d) := by
  have eq : capped t xs = capped t (xs.filter (· < d)) := by
    clear hd hs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have e := ih (fun j hj => hg j (by simp [hj]))
      by_cases hi : i < d
      · simp [capped,hi] at e ⊢
        exact e
      · have z : cap t i = 0 := by unfold cap; have := hg i (by simp); omega
        simp [capped,hi,z] at e ⊢
        exact e
  have per : (xs.filter (· < d)).Perm (range d) := by
    apply (perm_ext_iff_of_nodup (hd.filter _) nodup_range).mpr
    intro i
    simp only [mem_filter,decide_eq_true_eq,mem_range]
    exact ⟨And.right,fun hi => ⟨hs (mem_range.mpr hi),hi⟩⟩
  exact eq.trans (per.map (cap t)).sum_eq

private theorem cap_initial (h : d ≤ z) :
    2*capped z (range d) = 2*(z : ℤ)*d - (d : ℤ)*(d-1 : ℤ) := by
  induction d with
  | zero => simp [capped]
  | succ d ih =>
    have e := ih (by omega)
    have he : cap z d = (z : ℤ)-d := by unfold cap; omega
    unfold capped at e ⊢
    rw [range_succ,map_append,sum_append,map_singleton,sum_singleton,he]
    push_cast
    linarith only [e]

theorem initial (h : Bottom U V k d l px py es)
    (hd : (es.map Edge.payment).Nodup) (hl : n*n+1 ≤ l) (hn : 0 < n) :
    let i := first d l
    let W := measured px py es
    freeAt U px i.t = i.b ∧
    2*W i.t = 2*(i.w : ℤ)*i.w - (d : ℤ)*(d-1 : ℤ) ∧
    Shape i n (height W i.t) := by
  let i := first d l
  let W := measured px py es
  have x : ∀ a ∈ px, i.t ≤ a := by
    intro a ha
    have := h.x a ha
    change i.b+i.l ≤ a at this
    exact (Nat.le_add_right _ _).trans this
  have y : ∀ a ∈ py, i.t ≤ a := h.y
  have same : i.t = i.b := rfl
  have many : d*(n*n)+d ≤ i.w := by
    change d*(n*n)+d ≤ (2*d+1)*l
    linarith only [Nat.mul_le_mul_left d hl,Nat.zero_le (d*l),Nat.zero_le l]
  have dp : d ≤ i.w := by omega
  have step : i.w ≤ i.t := Nat.le_mul_of_pos_right _ (show 0 < l by omega)
  have pay := cap_gap hd h.missing (t := 2*i.t)
    (fun a ha => (h.gap a ha).imp_right (fun q => (Nat.le_add_left _ _).trans q))
  have eq : 2*W i.t = 2*(i.w : ℤ)*i.w - (d : ℤ)*(d-1 : ℤ) := by
    have cs := cap_initial (d := d) (z := 2*i.t) (by omega)
    simp only [W,measured,cap_zero x,cap_zero y,pay]
    dsimp [i,first] at cs ⊢
    linarith only [cs]
  have pos : 0 ≤ W i.t := by
    have sq := Nat.mul_le_mul dp dp
    have sq' : (d : ℤ)*d ≤ (i.w : ℤ)*i.w := by exact_mod_cast sq
    linarith only [sq',eq,Int.natCast_nonneg d,mul_self_nonneg (i.w : ℤ)]
  let v := height W i.t
  obtain ⟨floorLow,floorHigh⟩ := floor pos
  have up : v ≤ i.w := by
    by_contra! hgt
    have le : (i.w : ℤ)+1 ≤ v := by omega
    have ne : 0 ≤ (d : ℤ)*(d-1 : ℤ) := by
      by_cases dz : d = 0
      · simp [dz]
      exact mul_nonneg (by omega) (by omega)
    have c := mul_self_le_mul_self (show (0 : ℤ) ≤ i.w+1 by omega) le
    unfold v at c
    linarith only [floorLow,eq,c,ne,Int.natCast_nonneg i.w]
  have low : i.w ≤ v+d := by
    by_contra! hgt
    have le : (v : ℤ)+1+d ≤ i.w := by omega
    have c := mul_self_le_mul_self (show (0 : ℤ) ≤ v+1+d by omega) le
    have r := mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg d)
    unfold v at c r
    linarith only [floorHigh,eq,c,r,Int.natCast_nonneg d,mul_self_nonneg (d : ℤ)]
  have fit : d ≤ unit v n :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hn hn)).mpr (by omega)
  have width : i.l = i.w := rfl
  have endErr : i.e = d := rfl
  have start : i.a = 0 := rfl
  change freeAt U px i.t = i.b ∧ _ ∧ Shape i n v
  refine ⟨?_,eq,⟨by omega,by omega,by omega,by omega,by omega,by simp [start],.inl start⟩⟩
  have hroom : i.b+i.l ≤ U := h.xRoom
  have no : before i.t px = 0 := by
    unfold before
    rw [filter_eq_nil_iff.mpr (fun j hj => by simp [Nat.not_lt.mpr (x j hj)])]
    rfl
  unfold freeAt
  omega

theorem terminal (placed : Placed U V p k px py pm es)
    (top : Top U V p k Δ (stop U px F w n l) s px py pm es)
    (bal : Balance px py es F w (tol w n)) (pos : 0 < w)
    (up : l ≤ w+2*unit w n) (low : w ≤ l+2*unit w n)
    (small : 2*unit w n ≤ w) :
    Shape (stop U px F w n l) n w ∧
    Counts U V k px py es (stop U px F w n l) := by
  let i := stop U px F w n l
  have shape : Shape i n w := by
    refine ⟨?_,?_,low,up,?_,?_,.inl rfl⟩ <;> dsimp [i,stop,tol] <;> omega
  have part := placed.partition
  have hx := part.xRanks.length_eq
  have hy := part.yRanks.length_eq
  have hz := part.paid.length_eq
  rw [length_append,length_range] at hx hy
  rw [length_append,length_map,length_range] at hz
  have ht := top.sizes_free part
  have rank := top.rank part
  rw [← count_free part.xRanks] at rank
  have room : U = i.t+i.l := top.sizes
  have eq : freeAt U px i.t = i.b := rfl
  change freeAt U px i.t = _ at rank
  change _ = _ + i.l ∧ _ ∧ _ at ht
  change Shape i n w ∧ Counts U V k px py es i
  have hl : i.l ≤ 2*w := by change l ≤ _; omega
  have he : i.e ≤ w := shape.small.trans (by omega)
  exact ⟨shape,Balance.counts bal hl he pos (by omega) eq
    (.inr (by omega)) (.inr (by omega)) (.inr (by omega))⟩

end Cut.Opening.Prepare.Schedule
