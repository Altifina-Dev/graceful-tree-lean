import Cut.ScaleHighFits
import Cut.SliceCosts

/-!
For fixed d the four depths on one side differ by at least 2d.
This exceeds the whole width of the window for high neighbors, so
different new lengths cannot coincide even before trial selection.
-/

namespace Cut.Heavy
open ScaleHigh Slice

abbrev Index := Bool × Bool × Bool

theorem card_index : Fintype.card Index = 8 := by decide

def slope (i : Index) : ℤ :=
  (if i.2.1 then -1 else 1) * (if i.2.2 then 2 else 1)

def offset (d : ℤ) (i : Index) : ℤ := slope i * d

def slot (S d : ℤ) (i : Index) : Slot := reference S i.1 (offset d i)

def Near (S : ℤ) (z : Slot) : Prop :=
  z.high = true ∧ (z.depth = 0 ∨
    (78000*T S ≤ 100000*z.depth ∧ 100000*z.depth ≤ 78000*T S + 2*S))

variable {S d e : ℤ} {i j : Index} {z z' : Slot}

theorem slope_ne : ∀ i, slope i ≠ 0 := by decide

theorem slope_inj : ∀ i j, i.1 = j.1 → slope i = slope j → i = j := by decide

theorem offset_size (pos : 0 ≤ d) (i : Index) :
    |offset d i| = d ∨ |offset d i| = 2*d := by
  obtain ⟨_,s,m⟩ := i
  cases s <;> cases m <;> simp [offset,slope,abs_of_nonneg pos,abs_mul]

theorem slot_band (a : Large S) (h : Parameter S d) (i : Index) :
    Band S (slot S d i).depth := by
  have := a.positive
  have := h.lo
  have := offset_size (d := d) (by omega) i
  exact h.band a _ (by omega)

theorem slot_cover (S : ℤ) {r : ℤ}
    (h : (r.natAbs : ℤ) = d ∨ (r.natAbs : ℤ) = 2*d) (b : Bool) :
    ∃ i, slot S d i = reference S b r := by
  simp only [Int.natCast_natAbs] at h
  rcases h with h | h <;> rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
  · exact ⟨(b,false,false),by simp [slot,offset,slope]⟩
  · exact ⟨(b,true,false),by simp [slot,offset,slope]⟩
  · exact ⟨(b,false,true),by simp [slot,offset,slope]⟩
  · exact ⟨(b,true,true),by simp [slot,offset,slope]⟩

theorem slot_high (S d : ℤ) (i : Index) : (slot S d i).high = i.1 := rfl

theorem slot_at (S : ℤ) (i : Index) : Function.Injective (fun d => slot S d i) := by
  intro d e eq
  exact mul_left_cancel₀ (slope_ne i) (reference_inj.mp eq).2

theorem slot_inj (a : Large S) (h : Parameter S d) : Function.Injective (slot S d) := by
  intro i j eq
  have := a.positive
  have := h.lo
  obtain ⟨side,off⟩ := reference_inj.mp eq
  exact slope_inj i j side (mul_right_cancel₀ (show d ≠ 0 by omega) off)

theorem slot_gap (a : Large S) (h : Parameter S d) (same : i.1 = j.1) (ne : i ≠ j) :
    2*d ≤ |(slot S d i).depth - (slot S d j).depth| := by
  have := a.positive
  have := h.lo
  have pos : 0 ≤ d := by omega
  have diff : slope i - slope j ≠ 0 :=
    sub_ne_zero.mpr (fun he => ne (slope_inj _ _ same he))
  have gap := mul_le_mul_of_nonneg_right (Int.one_le_abs diff) pos
  rw [one_mul] at gap
  have le : d ≤ |offset d i - offset d j| := by
    unfold offset
    rw [← sub_mul,abs_mul,abs_of_nonneg pos]
    omega
  simp only [slot,reference,same,abs_eq_max_neg] at le ⊢
  split <;> omega

theorem near_cost {r s : Slot} (a : Large S)
    (br : Band S r.depth) (bs : Band S s.depth)
    (hz : Near S z) (hz' : Near S z') (eq : cost r z = cost s z') :
    r.high = s.high ∧ |r.depth-s.depth| = |z.depth-z'.depth| ∧
      100000 * |r.depth-s.depth| ≤ 2*S := by
  have := a.positive
  obtain ⟨u,h⟩ := hz
  obtain ⟨v,k⟩ := hz'
  unfold T at h k
  unfold Band at br bs
  simp only [cost,u,v] at eq
  cases b : r.high <;> cases c : s.high <;>
    simp [b,c] at eq ⊢ <;> simp only [abs_eq_max_neg] at eq ⊢ <;> omega

theorem cost_at (a : Large S) (i : Index) (hz : Near S z)
    (hd : Parameter S d) (he : Parameter S e)
    (eq : cost (slot S d i) z = cost (slot S e i) z) : d = e := by
  obtain ⟨_,dep,_⟩ := near_cost a (slot_band a hd i) (slot_band a he i) hz hz eq
  rw [sub_self,abs_zero,abs_eq_zero,sub_eq_zero] at dep
  apply slot_at S i
  simp only [slot,reference] at dep ⊢
  rw [dep]

theorem cost_inj (a : Large S) (h : Parameter S d)
    (f : Index → Slot) (hf : ∀ i, Near S (f i)) :
    Function.Injective (fun i => cost (slot S d i) (f i)) := by
  intro i j eq
  obtain ⟨side,_,bound⟩ := near_cost a (slot_band a h i) (slot_band a h j) (hf i) (hf j) eq
  by_contra ne
  have := slot_gap a h (i := i) (j := j) side ne
  have := h.lo
  have := a.positive
  omega

#print axioms slot_inj
#print axioms cost_inj
#print axioms cost_at

end Cut.Heavy
