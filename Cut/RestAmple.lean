import Cut.RestFunding

/-!
The final step loses the same number of positions as there are
resting ends. Retain slack in the neighborhood size for that change.
-/

namespace Cut.Opening.Prepare.Rest
open List Schedule
variable {n w v N D B L F : ℕ} {W : ℕ → ℤ} {i j : Cutoff}

private theorem gap_size (hn : 1000000000 ≤ n) (hw : 100*n*n ≤ w)
    (hi : Schedule.Shape i n w) (hj : Schedule.Shape j n v)
    (ch : v ≤ w+unit w n ∧ w ≤ v+unit w n ∧ unit v n ≤ 3*unit w n)
    (mv : i.t < j.t)
    (lo : (2*n+30)*w ≤ n*(j.t-i.t)) (up : n*(j.t-i.t) ≤ (2*n+40)*w)
    (loss : j.b+i.t ≤ i.b+j.t ∧ i.b+j.t ≤ j.b+i.t+unit w n) :
    ∃ q, j.b = i.b+2*i.w+q+(i.l-j.l) ∧ 25*w ≤ n*q ∧ n*q ≤ 45*w := by
  let c := unit w n
  let cost := i.b+2*i.w+(i.l-j.l)
  have hc : 1000000000*(n*c) ≤ w := (precision hn hw).2.1
  have a : i.w ≤ w+2*c := hi.upper
  have b : w ≤ i.w+2*c := hi.lower
  have l := hj.narrow
  have u := hi.wide
  have mg : i.l-j.l ≤ 9*c := by unfold c; omega
  have left : cost + (j.t-i.t) ≤ j.b + 2*w+14*c := by unfold cost c at *; omega
  have right : j.b + 2*w ≤ cost + (j.t-i.t)+4*c := by unfold cost c at *; omega
  have he : n*cost + 25*w ≤ n*j.b := by
    linarith only [Nat.mul_le_mul_left n left,lo,hc,Nat.zero_le (n*c)]
  have he' : n*j.b ≤ n*cost + 45*w := by
    linarith only [Nat.mul_le_mul_left n right,up,hc,Nat.zero_le (n*c)]
  have cmp := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) he)
    (show 0 < n by omega)
  refine ⟨j.b-cost,by unfold cost at *; omega,?_⟩
  rw [Nat.mul_sub]
  omega

private theorem roomy {r q : ℕ} (size : Size n D) (hw : 100*n*n ≤ w)
    (hi : Schedule.Shape i n w) (hj : Schedule.Shape j n v)
    (ch : v ≤ w+unit w n ∧ w ≤ v+unit w n ∧ unit v n ≤ 3*unit w n)
    (mv : i.t < j.t)
    (lo : (2*n+30)*w ≤ n*(j.t-i.t)) (up : n*(j.t-i.t) ≤ (2*n+40)*w)
    (loss : j.b+i.t ≤ i.b+j.t ∧ i.b+j.t ≤ j.b+i.t+unit w n)
    (ok : Gap B D N r q (scalar i) (scalar j)) :
    ∃ r', Gap B D N r' q (scalar i) (scalar j) ∧ 300000*r' ≤ q := by
  have hn := size.large
  obtain ⟨q',eq,lq,_⟩ := gap_size hn hw hi hj ch mv lo up loss
  have cnt : j.b = i.b+2*i.w+q+(i.l-j.l) := ok.count
  have agree : q = q' := by omega
  subst q'
  let c := unit w n
  obtain ⟨cp,hc,_⟩ := precision hn hw
  change 1000000000*(n*c) ≤ w at hc
  have sp : 300000*(32*c) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [hc,lq,Nat.zero_le (n*c)]
  have ia := hi.narrow
  have ib := hi.wide
  have ja := hj.narrow
  have jb := hj.wide
  have ie := hi.small
  have je := hj.small
  have il := hi.lower
  have ih := hi.upper
  refine ⟨32*c,?_,sp⟩
  refine ⟨ok.denom,ok.large,ok.width,ok.room,by unfold c; omega,by omega,ok.scale,
    ?_,?_,?_,?_,?_,?_,ok.move,ok.count,?_,?_⟩ <;>
    simp only [scalar,Cutoff.site,Site.mergers,c] <;> omega

variable {U V k x y : ℕ} {px py : List ℕ} {es : List Edge}
    {start last : Cutoff}

local notation "W0" => measured px py es
local notation "bd" => boundary U px W0 n start last

theorem finish_gap (h : Data U V k n D N B px py es start last)
    (a : start.t ≤ x) (s : Step W0 n x last.t) :
    ∃ r q, Gap B D N r q (scalar (bd x)) (scalar last) ∧ 300000*r ≤ q := by
  obtain ⟨r,q,ok,_⟩ := h.stride a le_rfl s
  have z : bd last.t = last := by rw [boundary,if_neg h.positive.ne',if_pos rfl]
  rw [z] at ok
  obtain ⟨ft,fs,fr⟩ := h.info a s.1.le
  obtain ⟨_,ss,sr⟩ := h.info h.positive.le le_rfl
  rw [z] at ss sr
  have bal := h.localTest x a s.1.le
  have size := h.many x a s.1.le
  have pos := s.1
  have len := (s.width h.range.scale).2
  have rise := bal.x.delta (a := x) (b := last.t) (by omega) (by omega)
  have mon := before_mono pos.le px
  obtain ⟨r',next,slack⟩ := roomy h.size
    (by linarith only [size,Nat.zero_le N,Nat.zero_le (n*n)]) fs ss
    (h.range.adjacent a le_rfl s) (by omega) (by rw [ft]; exact s.2.1)
    (by rw [ft]; exact s.2.2) (by unfold tol at rise; omega) ok
  exact ⟨r',q,next,slack⟩

end Cut.Opening.Prepare.Rest
