import Cut.PathsEnd

/-!
Trial cost from the positive-part width. The main terms in twice the
upper X displacement and the signed mark displacement are l²−l and l.
The integer calculation keeps their cancellation.
-/

namespace Cut.Opening
open List Exchange

def above (t : ℕ) (xs : List ℕ) := (xs.map (· - t)).sum

theorem above_cap (t : ℕ) (xs : List ℕ) :
    capped t xs = above t xs + (t : ℤ)*xs.length - xs.sum := by
  induction xs with
  | nil => simp [above,capped]
  | cons i xs ih =>
    unfold capped above at ih ⊢
    rw [map_cons,map_cons,sum_cons,sum_cons,sum_cons,length_cons,ih]
    simp only [cap,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    omega

private theorem sum_bound {xs : List ℕ} {u : ℕ} (h : ∀ i ∈ xs, i ≤ u) :
    xs.sum ≤ u*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h' := ih (fun i hi => h i (mem_cons_of_mem _ hi))
    have := h x (mem_cons_self ..)
    rw [sum_cons,length_cons,Nat.mul_succ]
    omega

private theorem short_band {u e : ℕ} {xs : List ℕ} (hd : xs.Nodup)
    (h : ∀ i ∈ xs, u ≤ i ∧ i < u+e) : xs.length ≤ e := by
  have hs : xs ⊆ interval u e := fun _ hi => mem_interval_iff.mpr (h _ hi)
  have := (subperm_of_subset hd hs).length_le
  rwa [interval,length_map,length_range] at this

theorem above_small {xs : List ℕ} {t e : ℕ} (hd : xs.Nodup)
    (h : ∀ i ∈ xs, i ≤ t+e) : above t xs ≤ e*e := by
  let ys := xs.filter (t < ·)
  have hlen : ys.length ≤ e := by
    refine short_band (u := t+1) (hd.filter _) ?_
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have := h i hi
    have := of_decide_eq_true hp
    omega
  have eq : above t xs = above t ys := by
    unfold ys above
    clear hd h hlen
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases hp : t < i
      · simp [hp,ih]
      · simp [hp,ih,show i-t = 0 by omega]
  rw [eq]
  unfold above
  refine (sum_bound (u := e) ?_).trans (Nat.mul_le_mul_left _ (by rw [length_map]; exact hlen))
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  have := h _ (mem_filter.mp hj).1
  omega

theorem Block.sum_rank {u e : ℕ} {xs : List ℕ} (h : Block u e xs) (hd : xs.Nodup) :
    let n := (xs.length : ℤ)
    let err := 2*n*e
    2*n*u + n*n - err ≤ 2*(xs.sum : ℤ)+n ∧
      2*(xs.sum : ℤ)+n ≤ 2*n*u + n*n + err := by
  intro n err
  obtain ⟨ys,hp,he⟩ := h.order hd
  have H := sum_estimate u ys
  rw [← hp.sum_eq, ← hp.length_eq] at H
  unfold err n
  rw [mul_assoc (2 : ℤ) _ (u : ℤ),mul_assoc (2 : ℤ) _ (e : ℤ),
    ← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
  omega

private theorem above_extra {t l e : ℕ} {xs prefixX extra : List ℕ}
    (h : xs.Perm (prefixX ++ extra)) (hd : xs.Nodup) (hl : extra.length = l)
    (low : ∀ i ∈ prefixX, i ≤ t) (high : ∀ i ∈ extra, t ≤ i)
    (he : Block t e extra) :
    (l : ℤ)*l - l - 2*l*e ≤ 2*(above t xs : ℤ) ∧
      2*(above t xs : ℤ) ≤ (l : ℤ)*l - l + 2*l*e := by
  have h0 : above t prefixX = 0 := by
    clear h hd
    induction prefixX with
    | nil => rfl
    | cons x xs ih =>
      have := ih (fun i hi => low i (mem_cons_of_mem _ hi))
      simpa [above,Nat.sub_eq_zero_of_le (low x (mem_cons_self ..))] using this
  have hc : capped t extra = 0 := by
    clear h hd hl he
    induction extra with
    | nil => rfl
    | cons x xs ih =>
      have := ih (fun i hi => high i (mem_cons_of_mem _ hi))
      simpa [capped,cap,Nat.sub_eq_zero_of_le (high x (mem_cons_self ..))] using this
  have ha : above t xs = above t extra := by
    unfold above at h0 ⊢
    rw [(h.map _).sum_eq,map_append,sum_append,h0,zero_add]
  have hs := he.sum_rank (h.nodup hd).of_append_right
  rw [above_cap,hl] at hc
  rw [hl] at hs
  rw [ha]
  dsimp only at hs
  constructor <;> linarith only [hs.1,hs.2,hc]

private theorem marked_total {t l e : ℕ} {held dummy working : List ℕ}
    (ht : l ≤ t) (hn : (held ++ working).length = 2*l)
    (hd : (dummy ++ working).Nodup) (hr : dummy.length = held.length)
    (hh : ∀ i ∈ held, i ≤ 2*t) (hy : ∀ i ∈ dummy, i ≤ 2*t)
    (hm : Block (t-l) e (dummy ++ working)) :
    let M := (t : ℤ)*(2*l) - (held ++ working).sum
    let E := 2*(l : ℤ)*e + 2*t*held.length
    (l : ℤ)-E ≤ M ∧ M ≤ (l : ℤ)+E := by
  intro M E
  have hs := hm.sum_rank hd
  dsimp only at hs
  rw [length_append,hr,← length_append,hn,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub ht,
    sum_append,Nat.cast_add] at hs
  have a : (held.sum : ℤ) ≤ 2*t*held.length := by exact_mod_cast sum_bound hh
  have b : (dummy.sum : ℤ) ≤ 2*t*held.length := by
    rw [← hr]
    exact_mod_cast sum_bound hy
  unfold M E
  rw [sum_append,Nat.cast_add]
  constructor <;> linarith only [hs.1,hs.2,a,b,Int.natCast_nonneg held.sum,
    Int.natCast_nonneg dummy.sum]

/-- At a trial boundary the last l X positions run from t upwards. A
full list of 2l trial marks would use the dummy ranks as well. The same
number of previously held ends take their place in the actual list. -/
structure TrialRanks (t l e : ℕ) (s : Boundary) (prefixX extra dummy : List ℕ) : Prop where
  width : l ≤ t
  split : s.x.Perm (prefixX ++ extra)
  x : s.x.Nodup
  y : s.y.Nodup
  sums : s.sums.Nodup
  more : extra.length = l
  old : ∀ i ∈ prefixX, i ≤ t
  new : ∀ i ∈ extra, t ≤ i
  upper : Block t e extra
  yBound : ∀ i ∈ s.y, i ≤ t+e
  zBound : ∀ i ∈ s.sums, i ≤ 2*t+e
  countX : s.x.length = s.y.length+l
  countZ : s.sums.length = 2*s.y.length
  marks : (s.held ++ s.active).length = 2*l
  full : (dummy ++ s.active).Nodup
  count : dummy.length = s.held.length
  held : ∀ i ∈ s.held, i ≤ 2*t
  fill : ∀ i ∈ dummy, i ≤ 2*t
  band : Block (t-l) e (dummy ++ s.active)

theorem TrialRanks.cost {t l e : ℕ} {s : Boundary} {prefixX extra dummy : List ℕ}
    (h : TrialRanks t l e s prefixX extra dummy) :
    let W := widthAt t s.x s.y s.sums
    let A := -excess s.x s.y s.sums (s.held ++ s.active)
    let E := 4*(l : ℤ)*e+3*(e : ℤ)*e+2*t*s.held.length
    W-(l : ℤ)*l-E ≤ A ∧ A ≤ W-(l : ℤ)*l+E := by
  intro W A E
  have hy : (above t s.y : ℤ) ≤ (e : ℤ)*e := by exact_mod_cast above_small h.y h.yBound
  have hz : (above (2*t) s.sums : ℤ) ≤ (e : ℤ)*e := by
    exact_mod_cast above_small h.sums h.zBound
  have hx := above_extra h.split h.x h.more h.old h.new h.upper
  have hm := marked_total h.width h.marks h.full h.count h.held h.fill h.band
  dsimp only at hm
  unfold W A E widthAt excess
  rw [above_cap,above_cap,above_cap,h.countX,h.countZ]
  push_cast
  constructor <;> linarith only [hy,hz,hx.1,hx.2,hm.1,hm.2,Int.natCast_nonneg (above t s.y),
    Int.natCast_nonneg (above (2*t) s.sums),Int.natCast_nonneg (e*e)]

#print axioms TrialRanks.cost

end Cut.Opening
