import Cut.ScheduleGap

/-!
Test free ranks by counting the prescribed positions in a window.
A high test can go beyond the universe at the final cutoff.
In that case we use the size of the full free list.
-/

namespace Cut.Opening.Prepare.Schedule
open List

def Thin (xs : List ℕ) (t w e : ℕ) : Prop :=
  before (t+4*w) xs ≤ before (t-4*w) xs + e

structure Balance (px py : List ℕ) (es : List Edge) (t w e : ℕ) : Prop where
  x : Thin px t w (e/4)
  y : Thin py t w (e/4)
  z : Thin (es.map Edge.payment) (2*t) w (e/4)
  skew : |(before t px : ℤ) - before t py| ≤ ↑(e/4)
  paid : |(before (2*t) (es.map Edge.payment) : ℤ) -
    ((before t px : ℤ) + before t py)| ≤ ↑(e/4)
  few : before t px + 2*w ≤ t
  deep : 4*w ≤ t

variable {U V k w t n e : ℕ} {px py : List ℕ} {es : List Edge} {i : Cutoff}

theorem Thin.delta {xs : List ℕ} {a b : ℕ} (h : Thin xs t w e)
    (lo : t ≤ a+4*w) (hi : b ≤ t+4*w) :
    before b xs ≤ before a xs + e :=
  (before_mono hi xs).trans (h.trans
    (Nat.add_le_add_right (before_mono (by omega : t-4*w ≤ a) xs) e))

private theorem total {xs : List ℕ} (a : ℕ) : before a xs ≤ xs.length :=
  length_filter_le _ _

theorem Balance.counts (h : Balance px py es i.t w i.e)
    (hl : i.l ≤ 2*w) (he : i.e ≤ w) (pos : 0 < w)
    (hu : i.t ≤ U) (rank : freeAt U px i.t = i.b)
    (hx : i.t+i.l+i.e ≤ U ∨ i.b+i.l+px.length ≤ U)
    (hy : i.t+i.e ≤ V ∨ i.b+py.length ≤ V)
    (hz : 2*i.t+i.e ≤ U+V-k ∨ 2*i.b+es.length ≤ U+V-k) :
    Counts U V k px py es i := by
  have room := h.deep
  have few := h.few
  have exactX : before i.t px + i.b = i.t := by unfold freeAt at rank; omega
  have r := h.skew
  have s := h.paid
  rw [abs_le] at r s
  refine ⟨by omega,by omega,by omega,rank,?_,?_,?_,?_,?_,?_⟩
  · have := h.x.delta (a := i.t-i.l-i.e) (b := i.t) (by omega) (by omega)
    unfold freeAt
    omega
  · have := h.x.delta (a := i.t) (b := i.t+i.l+i.e) (by omega) (by omega)
    have full := total (xs := px) (i.t+i.l+i.e)
    unfold freeAt
    omega
  · have := h.y.delta (a := i.t-i.e) (b := i.t) (by omega) (by omega)
    unfold freeAt
    omega
  · have := h.y.delta (a := i.t) (b := i.t+i.e) (by omega) (by omega)
    have full := total (xs := py) (i.t+i.e)
    unfold freeAt
    omega
  · have := h.z.delta (a := 2*i.t-i.e) (b := 2*i.t) (by omega) (by omega)
    unfold freeAt
    omega
  · have := h.z.delta (a := 2*i.t) (b := 2*i.t+i.e) (by omega) (by omega)
    have full := total (xs := es.map Edge.payment) (2*i.t+i.e)
    rw [length_map] at full
    unfold freeAt
    omega

def middle (U : ℕ) (px : List ℕ) (t w n : ℕ) : Cutoff :=
  ⟨t,freeAt U px t,w-unit w n,w,unit w n/1000,w/(2*n)⟩

theorem middle_choice {W : ℕ → ℤ} (hn : 1000000000 ≤ n)
    (hw : 10000*n*n ≤ w) (hp : 0 ≤ W t) (eq : w = height W t) :
    let j := middle U px t w n
    Shape j n w ∧ j.a ≠ 0 ∧
    Scale (W t) j.w n j.a (unit w n) j.e t 0 ∧ j.l+unit w n = j.w := by
  have hs : unit w n ≤ w := Nat.div_le_self _ _
  have fact : 2*n*(w/(2*n)) ≤ w := Nat.mul_div_le _ _
  have strict : w < 2*n*(w/(2*n)+1) := Nat.lt_mul_div_succ w (by omega)
  have size : 2000*n ≤ w/(2*n) := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by linarith only [hw,Nat.zero_le (n*n)])
  have lo : w ≤ 3*n*(w/(2*n)) := by
    linarith only [strict,Nat.mul_le_mul_left n (show 2 ≤ w/(2*n) by omega)]
  have he := floor hp
  rw [← eq] at he
  dsimp only [middle]
  refine ⟨⟨?_,?_,?_,?_,?_,fact,.inr lo⟩,by omega,
    ⟨he.1,he.2,by omega,size,rfl,rfl,?_,by simp⟩,by omega⟩ <;> (try dsimp) <;> omega

end Cut.Opening.Prepare.Schedule
