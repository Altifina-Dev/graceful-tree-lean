import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Cyclic matchings and interlacing of odd numbers of copies in Sections 7 and 8.
All ranks are integers. The upper endpoint of each interval is excluded.
-/

namespace Cut.Cyclic

open Set

def interval (a b : ℤ) := {i : ℤ | a ≤ i ∧ i < b}

abbrev first (n : ℤ) := interval 0 n

@[simp] theorem mem_interval {a b i : ℤ} : i ∈ interval a b ↔ a ≤ i ∧ i < b := Iff.rfl

/-- Shift the origin of a consecutive list of ranks. -/
theorem translate {α : Type*} {s : Set α} {f : α → ℤ} {a b : ℤ}
    (h : BijOn f s (interval a b)) (c : ℤ) :
    BijOn (fun i => c + f i) s (interval (c+a) (c+b)) := by
  refine BijOn.mk ?_ ?_ ?_
  · intro i hi
    have := h.mapsTo hi
    simp only [mem_interval] at *
    omega
  · intro i hi j hj hij
    exact h.injOn hi hj (add_left_cancel hij)
  · intro z hz
    obtain ⟨i, hi, he⟩ := h.surjOn (show z - c ∈ interval a b by
      simp only [mem_interval] at *
      omega)
    exact ⟨i, hi, by dsimp; omega⟩

/-- Shift by r on a block of length 2r+1. -/
def shift (r i : ℤ) : ℤ := if i ≤ r then i + r else i - r - 1

theorem shift_mod {r i : ℤ} (hi : i ∈ first (2*r+1)) :
    shift r i = (i+r) % (2*r+1) := by
  simp only [first, mem_interval] at hi
  unfold shift
  split
  · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · rw [show i+r = (i-r-1) + (2*r+1) by omega, Int.add_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)]

theorem shift_bij (r : ℤ) :
    BijOn (shift r) (first (2*r+1)) (first (2*r+1)) := by
  refine BijOn.mk ?_ ?_ ?_
  · intro i hi
    simp only [first, mem_interval, shift] at *
    split <;> omega
  · intro i hi j hj h
    simp only [first, mem_interval, shift] at *
    split_ifs at h <;> omega
  · intro j hj
    simp only [first, mem_interval] at hj
    by_cases h : r ≤ j
    · refine ⟨j-r, ?_, ?_⟩ <;> simp only [first, mem_interval, shift] <;> omega
    · refine ⟨j+r+1, ?_, ?_⟩ <;> simp only [first, mem_interval, shift] <;> omega

/-- The non-wrapping and wrapping halves supply alternate sums. -/
theorem shift_sums (r : ℤ) :
    BijOn (fun i => i + shift r i) (first (2*r+1)) (interval r (3*r+1)) := by
  refine BijOn.mk ?_ ?_ ?_
  · intro i hi
    simp only [first, mem_interval, shift] at *
    split <;> omega
  · intro i hi j hj h
    simp only [first, mem_interval, shift] at *
    split_ifs at h <;> omega
  · intro z hz
    simp only [mem_interval] at hz
    by_cases h : (z-r) % 2 = 0
    · refine ⟨(z-r)/2, ?_, ?_⟩ <;> simp only [first, mem_interval, shift] <;> omega
    · refine ⟨(z+r+1)/2, ?_, ?_⟩ <;> simp only [first, mem_interval, shift] <;> omega

/-- The denominator p=2k−1 is odd. The join uses every mark and pays
exactly the gap between the grown outer and reversed inner intervals. -/
theorem meeting (k outer : ℤ) :
    let p := 2*k-1
    let j := fun i : ℤ => (i+k-1) % p
    BijOn j (first p) (first p) ∧
    BijOn (fun i => outer + (i-p) + j i) (first p)
      (interval (outer-k) (outer+k-1)) := by
  intro p j
  have hp : p = 2*(k-1)+1 := by unfold p; omega
  have hj (i : ℤ) (hi : i ∈ first p) : shift (k-1) i = j i := by
    unfold j
    rw [hp, show i+k-1 = i+(k-1) by omega]
    exact shift_mod (hp ▸ hi)
  constructor
  · rw [hp]
    exact (shift_bij (k-1)).congr (fun i hi => hj i (hp.symm ▸ hi))
  · have h := translate (shift_sums (k-1)) (outer-p)
    rw [hp, show outer-k = outer-p+(k-1) by omega,
      show outer+k-1 = outer-p+(3*(k-1)+1) by omega]
    apply h.congr
    intro i hi
    dsimp only
    rw [hj i (hp.symm ▸ hi)]
    omega

/-- In copy x of 2d+1 squares, the second list uses residue −1−2x. -/
def residue (d x : ℤ) : ℤ := if x ≤ d then 2*d-2*x else 4*d+1-2*x

theorem residue_mod {d x : ℤ} (hx : x ∈ first (2*d+1)) :
    residue d x = (-1-2*x) % (2*d+1) := by
  simp only [first, mem_interval] at hx
  unfold residue
  split
  · rw [show -1-2*x = (2*d-2*x) - (2*d+1) by omega, Int.sub_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [show -1-2*x = (4*d+1-2*x) - (2*d+1) - (2*d+1) by omega,
      Int.sub_emod_right, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

theorem residue_bij (d : ℤ) :
    BijOn (residue d) (first (2*d+1)) (first (2*d+1)) := by
  refine BijOn.mk ?_ ?_ ?_
  · intro i hi
    simp only [first, mem_interval, residue] at *
    split <;> omega
  · intro i hi j hj h
    simp only [first, mem_interval, residue] at *
    split_ifs at h <;> omega
  · intro y hy
    simp only [first, mem_interval] at hy
    by_cases h : y % 2 = 0
    · refine ⟨d-y/2, ?_, ?_⟩ <;> simp only [first, mem_interval, residue] <;> omega
    · refine ⟨2*d-y/2, ?_, ?_⟩ <;> simp only [first, mem_interval, residue] <;> omega

theorem residue_sums (d : ℤ) :
    BijOn (fun x => x + residue d x) (first (2*d+1)) (interval d (d+(2*d+1))) := by
  refine BijOn.mk ?_ ?_ ?_
  · intro i hi
    simp only [first, mem_interval, residue] at *
    split <;> omega
  · intro i hi j hj h
    simp only [first, mem_interval, residue] at *
    split_ifs at h <;> omega
  · intro y hy
    simp only [mem_interval] at hy
    by_cases h : y ≤ 2*d
    · refine ⟨2*d-y, ?_, ?_⟩ <;> simp only [first, mem_interval, residue] <;> omega
    · refine ⟨4*d+1-y, ?_, ?_⟩ <;> simp only [first, mem_interval, residue] <;> omega

/-- Joining two X blocks to the same Y block, with the second shifted
by one block width. The first unpaid sum has rank zero. -/
def passRank (r : ℤ) (p : ℤ × Bool) :=
  p.1 + shift r p.1 - r + if p.2 then 2*r+1 else 0

theorem pass_bij (r : ℤ) :
    BijOn (passRank r) (first (2*r+1) ×ˢ univ) (first (2*(2*r+1))) := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨i,b⟩ ⟨hi,_⟩
    have := (shift_sums r).mapsTo hi
    simp only [first, mem_interval, passRank] at *
    split <;> omega
  · rintro ⟨i,b⟩ ⟨hi,_⟩ ⟨j,c⟩ ⟨hj,_⟩ he
    obtain ⟨u,v⟩ := (shift_sums r).mapsTo hi
    obtain ⟨u',v'⟩ := (shift_sums r).mapsTo hj
    dsimp only at u v u' v'
    cases b <;> cases c <;> simp only [passRank, Bool.false_eq_true, if_false, if_true] at he
    · exact Prod.ext ((shift_sums r).injOn hi hj (by dsimp only; omega)) rfl
    · omega
    · omega
    · exact Prod.ext ((shift_sums r).injOn hi hj (by dsimp only; omega)) rfl
  · intro z hz
    simp only [first, mem_interval] at hz
    by_cases h : z < 2*r+1
    · obtain ⟨i, hi, he⟩ := (shift_sums r).surjOn
        (show z+r ∈ interval r (3*r+1) by simp only [mem_interval]; omega)
      dsimp only at he
      exact ⟨(i,false), ⟨hi, trivial⟩, by simp only [passRank, Bool.false_eq_true, if_false]; omega⟩
    · obtain ⟨i, hi, he⟩ := (shift_sums r).surjOn
        (show z-r-1 ∈ interval r (3*r+1) by simp only [mem_interval]; omega)
      dsimp only at he
      exact ⟨(i,true), ⟨hi, trivial⟩, by simp only [passRank, if_true]; omega⟩

private theorem locate (f : ℤ → ℤ) {k l z : ℤ} (h : k ≤ l)
    (hz : z ∈ interval (f k) (f l)) :
    ∃ r ∈ interval k l, z ∈ interval (f r) (f (r+1)) := by
  induction l, h using Int.le_induction with
  | base => simp only [mem_interval] at hz; omega
  | succ j _ ih =>
    simp only [mem_interval] at hz
    by_cases hj : z < f j
    · obtain ⟨r, hr, hzr⟩ := ih ⟨hz.1, hj⟩
      exact ⟨r, ⟨hr.1, by have := hr.2; omega⟩, hzr⟩
    · exact ⟨j, ⟨by omega, by omega⟩, ⟨by omega, hz.2⟩⟩

/-- Concatenate bijections in consecutive rows. Row r starts at b r. -/
theorem layers {α : Type*} {k l : ℤ} {s : Set α} {f : α → ℤ}
    (b : ℤ → ℤ) (row : α → ℤ) (hkl : k ≤ l)
    (hb : ∀ i j, k ≤ i → i ≤ j → b i ≤ b j)
    (hr : MapsTo row s (interval k l))
    (hf : ∀ r ∈ interval k l,
      BijOn f {x | x ∈ s ∧ row x = r} (interval (b r) (b (r+1)))) :
    BijOn f s (interval (b k) (b l)) := by
  have inside (x : α) (hx : x ∈ s) := (hf _ (hr hx)).mapsTo (show
    x ∈ {y | y ∈ s ∧ row y = row x} from ⟨hx, rfl⟩)
  refine BijOn.mk ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,v⟩ := hr hx
    obtain ⟨p,q⟩ := inside x hx
    exact ⟨le_trans (hb _ _ le_rfl u) p, lt_of_lt_of_le q (hb _ _ (by omega) (by omega))⟩
  · intro x hx y hy he
    obtain ⟨u,v⟩ := hr hx
    obtain ⟨u',v'⟩ := hr hy
    obtain ⟨p,q⟩ := inside x hx
    obtain ⟨p',q'⟩ := inside y hy
    have eq : row x = row y := by
      rcases lt_trichotomy (row x) (row y) with h | h | h
      · have := hb (row x+1) (row y) (by omega) (by omega)
        omega
      · exact h
      · have := hb (row y+1) (row x) (by omega) (by omega)
        omega
    exact (hf _ (hr hx)).injOn ⟨hx, rfl⟩ ⟨hy, eq.symm⟩ he
  · intro z hz
    obtain ⟨r, hr', hzr⟩ := locate b hkl hz
    obtain ⟨x, ⟨hx, _⟩, he⟩ := (hf r hr').surjOn hzr
    exact ⟨x, hx, he⟩

/-- Interlace a copies, using a distinct residue for each copy. -/
theorem interlace {α : Type*} {s : Set α} {f : α → ℤ} {g : ℤ → ℤ}
    {a c k l : ℤ} (ha : 0 ≤ a) (hkl : k ≤ l)
    (hf : BijOn f s (interval k l))
    (hg : BijOn g (first a) (interval c (c+a))) :
    BijOn (fun p : ℤ × α => a*f p.2 + g p.1) (first a ×ˢ s)
      (interval (a*k+c) (a*l+c)) := by
  refine layers (fun r => a*r+c) (fun p : ℤ × α => f p.2) hkl
    (fun i j _ h => add_le_add_right (mul_le_mul_of_nonneg_left h ha) _) ?_ ?_
  · intro x hx
    exact hf.mapsTo hx.2
  intro r hr
  have h := translate hg (a*r)
  rw [show a*r+(c+a) = a*(r+1)+c by ring] at h
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨x,i⟩ ⟨⟨hx,_⟩,eq⟩
    change f i = r at eq
    dsimp only
    rw [eq]
    exact h.mapsTo hx
  · rintro ⟨x,i⟩ ⟨⟨hx,hi⟩,eq⟩ ⟨y,j⟩ ⟨⟨hy,hj⟩,eq'⟩ he
    have hij : i = j := hf.injOn hi hj (eq.trans eq'.symm)
    subst j
    exact Prod.ext (hg.injOn hx hy (add_left_cancel he)) rfl
  · intro z hz
    obtain ⟨i, hi, he⟩ := hf.surjOn hr
    obtain ⟨x, hx, hxe⟩ := h.surjOn hz
    exact ⟨(x,i), ⟨⟨hx, hi⟩, he⟩, by dsimp only; rw [he]; exact hxe⟩

#print axioms shift_bij
#print axioms shift_sums
#print axioms residue_bij
#print axioms residue_sums
#print axioms meeting
#print axioms pass_bij
#print axioms interlace

end Cut.Cyclic
