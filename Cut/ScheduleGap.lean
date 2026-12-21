import Cut.ScheduleWalk

/-!
The walk uses actual positions. Returning to free ranks loses only
the omitted positions and the number of mergers. The estimates here
also allow the two endpoint widths to be specified separately.
-/

namespace Cut.Opening.Prepare.Schedule

structure Size (n D : ℕ) : Prop where
  denom : 4 ≤ D
  large : 1000000000 ≤ n
  sparse : 100000000*(D*D) ≤ n

def unit (w n : ℕ) := w/(n*n)

structure Shape (i : Cutoff) (n w : ℕ) : Prop where
  lower : w ≤ i.w+2*unit w n
  upper : i.w ≤ w+2*unit w n
  narrow : w ≤ i.l+2*unit w n
  wide : i.l ≤ w+2*unit w n
  small : i.e ≤ unit w n
  moves : 2*n*i.a ≤ w
  active : i.a = 0 ∨ w ≤ 3*n*i.a

variable {n w v N D B L F : ℕ} {W : ℕ → ℤ} {i j : Cutoff}

theorem precision (hn : 1000000000 ≤ n) (hw : 100*n*n ≤ w) :
    100 ≤ unit w n ∧ 1000000000*(n*unit w n) ≤ w ∧
    1000000000*unit w n ≤ w := by
  have pos : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  have he : n*n*unit w n ≤ w := Nat.mul_div_le _ _
  have u : 100 ≤ unit w n := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [← Nat.mul_assoc]; exact hw)
  have p := Nat.mul_le_mul_right (n*unit w n) hn
  rw [← Nat.mul_assoc n n] at p
  have h := Nat.le_mul_of_pos_left (unit w n) (show 0 < n by omega)
  omega

theorem Step.width {x y : ℕ} (h : Step W n x y) (hn : 100 ≤ n) :
    2*height W x ≤ y-x ∧ y-x ≤ 3*height W x := by
  obtain ⟨_,u,v⟩ := h
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [u,Nat.zero_le (height W x)]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [v,Nat.mul_le_mul_right (height W x) (show 40 ≤ n by omega)]

theorem Range.adjacent {x y : ℕ} (h : Range W L F n)
    (hx : L ≤ x) (hy : y ≤ F) (s : Step W n x y) :
    height W y ≤ height W x + unit (height W x) n ∧
    height W x ≤ height W y + unit (height W x) n ∧
    unit (height W y) n ≤ 3*unit (height W x) n := by
  have hn := h.scale
  have pos : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  have he := s.1
  have len := (s.width hn).2.trans (Nat.mul_le_mul_right _ (show 3 ≤ 4*n by omega))
  obtain ⟨a,b⟩ := h.closeness hx he.le hy le_rfl he.le len
  have m := h.many x hx (by omega)
  have u : height W y - height W x ≤ unit (height W x) n := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    omega
  have v : height W x - height W y ≤ unit (height W x) n := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    omega
  refine ⟨by omega,by omega,?_⟩
  have g : height W x < n*n*(unit (height W x) n + 1) := Nat.lt_mul_div_succ _ pos
  have f : n*n*unit (height W y) n ≤ height W y := Nat.mul_div_le _ _
  apply Nat.le_of_mul_le_mul_left _ pos
  have more : 2*unit (height W x) n ≤ n*n*unit (height W x) n :=
    Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_right n (show 0 < n by omega); omega)
  have many : 100 ≤ unit (height W x) n := (Nat.le_div_iff_mul_le pos).mpr
    (by rw [← Nat.mul_assoc]; exact m)
  linarith only [g,f,Nat.mul_le_mul_left (n*n) many,more,
    Nat.sub_le_iff_le_add.mp u,pos]

private theorem gap_size (hn : 1000000000 ≤ n) (hw : 100*n*n ≤ w)
    (hi : Shape i n w) (hj : Shape j n v)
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

theorem gap (size : Size n D) (hw : 100*n*n ≤ w)
    (hi : Shape i n w) (hj : Shape j n v)
    (ch : v ≤ w+unit w n ∧ w ≤ v+unit w n ∧ unit v n ≤ 3*unit w n)
    (mv : i.t < j.t)
    (lo : (2*n+30)*w ≤ n*(j.t-i.t)) (up : n*(j.t-i.t) ≤ (2*n+40)*w)
    (loss : j.b+i.t ≤ i.b+j.t ∧ i.b+j.t ≤ j.b+i.t+unit w n)
    (large : 2*N ≤ w) (deep : 4*w ≤ i.t) (room : 80*i.b ≤ (B+1)*w) :
    ∃ r q, Gap B D N r q (scalar i) (scalar j) ∧
      20*j.a ≤ q ∧ (j.a = 0 ∨ 8*r ≤ j.a) := by
  have hn := size.large
  have pos : 0 < n := by omega
  obtain ⟨q,hq,lq,uq⟩ := gap_size hn hw hi hj ch mv lo up loss
  let c := unit w n
  obtain ⟨cp,hc,hc'⟩ := precision hn hw
  change 1000000000*(n*c) ≤ w at hc
  change 1000000000*c ≤ w at hc'
  have hl := hi.lower
  have hh := hi.upper
  have half : w ≤ 2*i.w := by unfold c at *; omega
  have sc : 100000*(D*D)*q ≤ i.w := by
    have e := Nat.mul_le_mul_right q size.sparse
    linarith only [e,half,uq,Nat.zero_le w]
  have rm : 40*i.b ≤ (B+1)*i.w := by
    have e := Nat.mul_le_mul_left (B+1) half
    rw [show (B+1)*(2*i.w) = 2*((B+1)*i.w) by ring] at e
    omega
  have sp : 100000*(32*c) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [hc,lq,Nat.zero_le (n*c)]
  have move : 20*i.a ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [hi.moves,lq,Nat.zero_le w]
  have next : 20*j.a ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [hj.moves,lq,show v ≤ w+c from ch.1,hc',Nat.zero_le c]
  have active : j.a = 0 ∨ 8*(32*c) ≤ j.a := by
    rcases hj.active with z | a
    · exact .inl z
    right
    apply Nat.le_of_mul_le_mul_left _ pos
    have bot : c ≤ n*c := Nat.le_mul_of_pos_left _ pos
    linarith only [a,show w ≤ v+c from ch.2.1,hc,bot,Nat.zero_le c]
  refine ⟨32*c,q,?_,next,active⟩
  have ia := hi.narrow
  have ib := hi.wide
  have ja := hj.narrow
  have jb := hj.wide
  have ie := hi.small
  have je := hj.small
  refine ⟨size.denom,?_,?_,rm,?_,sp,sc,?_,?_,?_,?_,?_,?_,move,hq,?_,?_⟩ <;>
    simp only [scalar,Cutoff.site,Site.mergers,c] <;> unfold c at * <;> omega

end Cut.Opening.Prepare.Schedule
