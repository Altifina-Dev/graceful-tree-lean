import Cut.ScheduleChange
import Mathlib.Data.Finset.Max

/-!
Square roots can lose a unit at every rounding if we add estimates
for successive steps.  Instead compare both endpoints with a maximum
on the entire interval, and cancel that maximum.
-/

namespace Cut.Opening.Prepare.Schedule
open Finset

structure Slow (W : ℕ → ℤ) (L F K : ℕ) : Prop where
  nonneg : ∀ t, L ≤ t → t ≤ F → 0 ≤ W t
  change : ∀ t, L ≤ t → t < F →
    (K : ℤ)*(W (t+1) - W t) ≤ height W (t+1) ∧
    (K : ℤ)*(W t - W (t+1)) ≤ height W (t+1)

variable {W : ℕ → ℤ} {L F K a b : ℕ}

theorem slow_of_counts {px py : List ℕ} {es : List Edge}
    (hd : (es.map Edge.payment).Nodup)
    (hw : ∀ t, L ≤ t → t ≤ F → 0 ≤ measured px py es t)
    (hc : ∀ t, L < t → t ≤ F →
      let u : ℤ := before (2*t) (es.map Edge.payment)
      let v : ℤ := before t px + before t py
      (K : ℤ)*(2*|u-v|+1) ≤ height (measured px py es) t) :
    Slow (measured px py es) L F K := by
  refine ⟨hw,?_⟩
  intro t hl ht
  have he := measured_increment (px := px) (py := py) hd t
  have hi := hc (t+1) (by omega) ht
  dsimp only at he hi
  generalize (before (2*(t+1)) (es.map Edge.payment) : ℤ) -
    ((before (t+1) px : ℤ) + before (t+1) py) = d at *
  have hp := le_abs_self d
  have hn := neg_le_abs d
  constructor
  · exact (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg K)).trans hi
  · exact (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg K)).trans hi

private theorem telescope (h : Slow W L F K)
    (ha : L ≤ a) (hab : a ≤ b) (hb : b ≤ F) {m : ℕ}
    (hm : ∀ t, a ≤ t → t ≤ b → height W t ≤ m) :
    (K : ℤ)*(W b - W a) ≤ (↑b-↑a : ℤ)*m ∧
    (K : ℤ)*(W a - W b) ≤ (↑b-↑a : ℤ)*m := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    obtain ⟨hp,hn⟩ := ih (by omega) (fun t l r => hm t l (by omega))
    obtain ⟨u,v⟩ := h.change b (by omega) hb
    have top := hm (b+1) (by omega) le_rfl
    push_cast
    constructor <;> linarith only [hp,hn,u,v,top]

private theorem cancel_max {s m : ℕ}
    (hs : 0 ≤ W s) (hm : 0 ≤ W m)
    (hh : (K : ℤ)*(W m - W s) ≤ (↑b-↑a : ℤ)*height W m)
    (hab : a ≤ b) :
    K*height W m + a ≤ K*(height W s+1) + b := by
  by_cases small : height W m ≤ height W s+1
  · exact Nat.add_le_add (Nat.mul_le_mul_left K small) hab
  have pos : 0 < (height W m : ℤ) := by omega
  have sq := (floor hm).1
  have sq' := (floor hs).2
  have pair : ((height W m : ℤ) - (height W s+1 : ℤ))*height W m ≤ W m - W s := by
    have c := mul_le_mul_of_nonneg_left
      (show (height W s+1 : ℤ) ≤ height W m by omega)
      (show (0 : ℤ) ≤ height W s+1 by omega)
    linarith only [sq,sq',c]
  have e := (mul_le_mul_of_nonneg_left pair (Int.natCast_nonneg K)).trans hh
  rw [← mul_assoc] at e
  have g := le_of_mul_le_mul_right e pos
  have : (K : ℤ)*height W m + a ≤ (K : ℤ)*(height W s+1) + b := by linarith only [g]
  exact_mod_cast this

theorem Slow.compare (h : Slow W L F K) (ha : L ≤ a) (hab : a ≤ b) (hb : b ≤ F) :
    K*height W b + a ≤ K*(height W a+1)+b ∧
    K*height W a + a ≤ K*(height W b+1)+b := by
  obtain ⟨m,hmem,hm⟩ := exists_max_image (Icc a b) (height W)
    ⟨a,mem_Icc.mpr ⟨le_rfl,hab⟩⟩
  obtain ⟨ham,hmb⟩ := mem_Icc.mp hmem
  have ha' := h.nonneg a ha (hab.trans hb)
  have hb' := h.nonneg b (ha.trans hab) hb
  have hm' := h.nonneg m (ha.trans ham) (hmb.trans hb)
  constructor
  · have u := (telescope h ha ham (hmb.trans hb) (m := height W m)
      (fun t l r => hm t (mem_Icc.mpr ⟨l,r.trans hmb⟩))).1
    have top := cancel_max ha' hm' u ham
    have bound := Nat.mul_le_mul_left K (hm b (mem_Icc.mpr ⟨hab,le_rfl⟩))
    omega
  · have u := (telescope h (ha.trans ham) hmb hb (m := height W m)
      (fun t l r => hm t (mem_Icc.mpr ⟨ham.trans l,r⟩))).2
    have top := cancel_max hb' hm' u hmb
    have bound := Nat.mul_le_mul_left K (hm a (mem_Icc.mpr ⟨le_rfl,hab⟩))
    omega

end Cut.Opening.Prepare.Schedule
