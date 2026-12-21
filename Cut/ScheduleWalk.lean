import Cut.ScheduleSlow

/-!
For a fixed starting width all sufficiently late targets are
reachable. First form an interval of endpoints with n small steps.
Then work backwards from any later target, taking one step given by
its own width. This is possible because the width changes slowly.
-/

namespace Cut.Opening.Prepare.Schedule
open Relation

def speed (n : ℕ) := 100*n*n*n

structure Range (W : ℕ → ℤ) (L F n : ℕ) : Prop where
  scale : 100 ≤ n
  many : ∀ t, L ≤ t → t ≤ F → 100*n*n ≤ height W t
  slow : Slow W L F (speed n)

def Step (W : ℕ → ℤ) (n i j : ℕ) : Prop :=
  i < j ∧
  (2*n+30)*height W i ≤ n*(j-i) ∧ n*(j-i) ≤ (2*n+40)*height W i

def lower (n w : ℕ) := 2*w+32*(w/n)
def upper (n w : ℕ) := 2*w+37*(w/n)

variable {n w v i j d a b L F : ℕ} {W : ℕ → ℤ}

private theorem band (hn : 100 ≤ n) (hw : 100*n*n ≤ w) :
    0 < w ∧ lower n w ≤ upper n w ∧ upper n w ≤ 3*w ∧
    4*w + n*lower n w ≤ n*upper n w := by
  have hp := Nat.mul_div_le w n
  have hq : w < n*(w/n+1) := Nat.lt_mul_div_succ w (by omega)
  have he := Nat.mul_le_mul_right (w/n) hn
  have hf : 100*n ≤ 100*n*n := Nat.le_mul_of_pos_right _ (by omega)
  unfold lower upper
  rw [Nat.mul_add n (w/n) 1] at hq
  exact ⟨by omega,by omega,by omega,by linarith only [hq,hf,hw]⟩

private theorem scale_bound (hn : 100 ≤ n) (hw : 100*n*n ≤ w)
    (hu : n*n*v ≤ n*n*w+w) (hl : n*n*w ≤ n*n*v+w)
    (hd : lower n w ≤ d) (he : d ≤ upper n w) :
    (2*n+30)*v ≤ n*d ∧ n*d ≤ (2*n+40)*v := by
  have hf : 100*n ≤ 100*n*n := Nat.le_mul_of_pos_right _ (by omega)
  have hp := Nat.mul_div_le w n
  have hq : w < n*(w/n+1) := Nat.lt_mul_div_succ w (by omega)
  have hu' : 10*n*v ≤ 10*n*w + w := by
    by_cases h : v ≤ w
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    have h' := Nat.mul_le_mul_right (v-w) (show 10*n ≤ n*n by
      exact Nat.mul_le_mul_right _ (by omega))
    rw [Nat.mul_sub,Nat.mul_sub] at h'
    omega
  have hl' : 10*n*w ≤ 10*n*v + w := by
    have h' := Nat.mul_le_mul_right (w-v) (show 10*n ≤ n*n by
      exact Nat.mul_le_mul_right _ (by omega))
    rw [Nat.mul_sub,Nat.mul_sub] at h'
    omega
  have u : (2*n+30)*v ≤ (2*n+30)*w+w := by
    have h' := Nat.mul_le_mul_right (v-w) (show 2*n+30 ≤ 10*n by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at h'
    omega
  have l : (2*n+40)*w ≤ (2*n+40)*v+w := by
    have h' := Nat.mul_le_mul_right (w-v) (show 2*n+40 ≤ 10*n by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at h'
    omega
  unfold lower at hd
  unfold upper at he
  constructor
  · linarith only [u,Nat.mul_le_mul_left n hd,hq,hf,hw]
  · linarith only [l,Nat.mul_le_mul_left n he,hp,Nat.zero_le w]

theorem Range.closeness (h : Range W L F n)
    (hi : L ≤ i) (hij : i ≤ j) (hj : j ≤ F) (e : i ≤ a) (f : a ≤ j)
    (hd : j-i ≤ 4*n*height W a) :
    n*n*height W j ≤ n*n*height W i+height W a ∧
    n*n*height W i ≤ n*n*height W j+height W a := by
  have hn := h.scale
  have hw := h.many a (hi.trans e) (f.trans hj)
  obtain ⟨u,v⟩ := h.slow.compare hi hij hj
  unfold speed at u v
  have up : 100*n*(n*n*height W j) ≤ 100*n*(n*n*height W i + height W a) := by
    linarith only [u, Nat.sub_add_cancel hij, hd,Nat.mul_le_mul_left n hw, Nat.zero_le (n*height W a)]
  have low : 100*n*(n*n*height W i) ≤ 100*n*(n*n*height W j + height W a) := by
    linarith only [v,Nat.sub_add_cancel hij,hd,Nat.mul_le_mul_left n hw, Nat.zero_le (n*height W a)]
  exact ⟨Nat.le_of_mul_le_mul_left up (by omega),Nat.le_of_mul_le_mul_left low (by omega)⟩

private theorem reach_interval (R : ℕ → ℕ → Prop) {s k t : ℕ} (hab : a ≤ b)
    (lo : s+k*a ≤ t) (hi : t ≤ s+k*b)
    (ok : ∀ i j, s ≤ i → i < j → j ≤ t → a ≤ j-i → j-i ≤ b → R i j)
    (ha : 0 < a) : ReflTransGen R s t := by
  induction k generalizing t with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at lo hi
    rw [le_antisymm hi lo]
  | succ k ih =>
    rw [Nat.succ_mul] at lo hi
    let i := max (s+k*a) (t-b)
    have h : s+k*a ≤ i := le_max_left _ _
    have f : i ≤ s+k*b := max_le (by exact Nat.add_le_add_left (Nat.mul_le_mul_left k hab) s)
      (by omega)
    have g : i+a ≤ t := by unfold i; omega
    have q : t-b ≤ i := le_max_right _ _
    exact .tail (ih h f (fun u v hu hv he => ok u v hu hv (by omega)))
      (ok i t (by omega) (by omega) le_rfl (by omega) (by omega))

private theorem reach_first (h : Range W L F n)
    (ht : j ≤ F) (lo : L+n*lower n (height W L) ≤ j)
    (hi : j ≤ L+n*upper n (height W L)) :
    ReflTransGen (Step W n) L j := by
  have hn := h.scale
  have hw := h.many L le_rfl (by omega)
  obtain ⟨hp,hab,he,_⟩ := band hn hw
  refine reach_interval _ hab lo hi ?_ (by unfold lower; omega)
  intro x y le lt bound low high
  have len : x-L ≤ 4*n*height W L := by
    linarith only [hi,lt,bound,Nat.mul_le_mul_left n he,Nat.sub_add_cancel le,
      Nat.zero_le (n*height W L)]
  obtain ⟨a,b⟩ := h.closeness le_rfl le (by omega) le_rfl le len
  exact ⟨lt,scale_bound hn hw a b low high⟩

private theorem room (h : Range W L F n) (ht : j ≤ F)
    (past : L+n*upper n (height W L) < j) :
    L+n*lower n (height W L)+lower n (height W j) ≤ j := by
  have hn := h.scale
  have hw := h.many L le_rfl (by omega)
  obtain ⟨_,_,u,g⟩ := band hn hw
  have hq := band hn (h.many j (by omega) ht)
  have short : lower n (height W j) ≤ 3*height W j := hq.2.1.trans hq.2.2.1
  have top := (h.slow.compare (a := L) le_rfl (by omega) ht).1
  have small : 100*n ≤ speed n := by
    unfold speed
    exact (Nat.le_mul_of_pos_right _ (show 0 < n by omega)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have top' : 100*n*height W j + L ≤ 100*n*(height W L+1)+j := by
    have hc := Nat.mul_le_mul_right (height W j-(height W L+1)) small
    rw [Nat.mul_sub,Nat.mul_sub] at hc
    omega
  have lowerBound : 100*n ≤ height W L := (Nat.le_mul_of_pos_right _ (by omega)).trans hw
  have len : n*lower n (height W L) ≤ 3*n*height W L := by
    linarith only [Nat.mul_le_mul_left n ((band hn hw).2.1.trans u)]
  let d := j-(L+n*lower n (height W L))
  have amount : L+n*lower n (height W L)+d = j := by unfold d; omega
  have large : 4*height W L ≤ d := by omega
  have budget := Nat.mul_le_mul_left n large
  have size := Nat.mul_le_mul_right d hn
  have cash := Nat.mul_le_mul_right (height W L) hn
  have enough : 100*n*(3*height W j) ≤ 100*n*d := by
    linarith only [top',amount,budget,len,lowerBound,cash,size,Nat.zero_le d]
  have := Nat.le_of_mul_le_mul_left enough (by omega)
  omega

theorem Range.reach (h : Range W L F n)
    (ht : j ≤ F) (lo : L+n*lower n (height W L) ≤ j) :
    ReflTransGen (Step W n) L j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j ≤ L+n*upper n (height W L)
    · exact reach_first h ht lo small
    have cash := room h ht (lt_of_not_ge small)
    have hw := h.many j (by omega) ht
    obtain ⟨hp,hab,he,_⟩ := band h.scale hw
    let i := j-lower n (height W j)
    have hi : L+n*lower n (height W L) ≤ i := by unfold i; omega
    have len : j-i = lower n (height W j) := by unfold i; omega
    have lt : i < j := by unfold lower at len; omega
    have dist : j-i ≤ 4*n*height W j :=
      (len.le.trans (hab.trans he)).trans (Nat.mul_le_mul_right _ (by have := h.scale; omega))
    obtain ⟨u,v⟩ := h.closeness (by omega) lt.le ht lt.le le_rfl dist
    exact .tail (ih i lt (by omega) hi)
      ⟨lt,scale_bound h.scale hw v u len.ge (len.le.trans hab)⟩

#print axioms Range.reach

end Cut.Opening.Prepare.Schedule
