import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
Outer positions for the end construction. A depth counts half-units
of the divided coordinates. Thus even depths represent single entries
and odd depths represent triples. The scale parameters s, S and T
retain their values in divided coordinates.
-/

namespace Cut.ScaleHigh

def radix : ℤ := 10000000000000000
def first : ℤ := 1048576
def cutoff : ℤ := 1073741824 * radix
def T (S : ℤ) := 1024*S
def mu (S : ℤ) := S / radix

def Dyadic (s : ℤ) := ∃ m : ℕ, s = 2^m

structure Large (S : ℤ) : Prop where
  dyad : Dyadic S
  big : 1237940039285380274899124224 ≤ S

structure Scale (S s : ℤ) : Prop where
  dyad : Dyadic s
  lower : first ≤ s
  upper : s ≤ T S

variable {s t S : ℤ}

theorem Dyadic.twice (h : Dyadic s) : Dyadic (2*s) := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨m+1,by rw [pow_succ, mul_comm]⟩

theorem Dyadic.gap (h : Dyadic s) (g : Dyadic t) (lt : s < t) : 2*s ≤ t := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := g
  have mn : m < n := by
    by_contra! e
    exact lt.not_ge (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) e)
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) mn

theorem Dyadic.around (h : Dyadic s) (g : Dyadic t) : t ≤ 8*s ∨ 16*s ≤ t := by
  have e : Dyadic (8*s) := by
    rw [show 8*s = 2*(2*(2*s)) by omega]
    exact h.twice.twice.twice
  rcases le_or_gt t (8*s) with l | l
  · exact .inl l
  · have := e.gap g l
    omega

theorem Large.of_exponent {m : ℕ} (big : 90 ≤ m) : Large (2^m) := by
  have le : (2:ℤ)^90 ≤ 2^m := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) big
  norm_num at le
  exact ⟨⟨m,rfl⟩,le⟩

theorem Large.top (h : Large S) : Dyadic (T S) := by
  obtain ⟨m,he⟩ := h.dyad
  exact ⟨10+m,by rw [pow_add,T,he]; rfl⟩

theorem Large.positive (h : Large S) : 0 < S := by have := h.big; omega

theorem Large.late (h : Large S) : cutoff ≤ S := by
  have := h.big
  unfold cutoff radix
  omega

theorem Scale.pos (h : Scale S s) : 1048576 ≤ s := h.lower

private theorem find_scale {q j : ℤ} (h : Dyadic q)
    (lo : 2*first ≤ j) (hi : j < 4*q) :
    ∃ s, Dyadic s ∧ first ≤ s ∧ s ≤ q ∧ 2*s ≤ j ∧ j < 4*s := by
  have f : Dyadic first := ⟨20,rfl⟩
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => unfold first at lo; norm_num at hi; omega
  | succ n ih =>
    by_cases small : j < 4*(2:ℤ)^n
    · obtain ⟨s,a,b,c,d,e⟩ := ih small
      rw [pow_succ]
      exact ⟨s,a,b,by unfold first at b; omega,d,e⟩
    have d : Dyadic (2^(n+1)) := ⟨n+1,rfl⟩
    have cmp : first ≤ (2:ℤ)^(n+1) := by
      by_contra! lt
      have := d.gap f lt
      omega
    exact ⟨_,d,cmp,le_rfl,by rw [pow_succ]; omega,hi⟩

theorem Large.scale (h : Large S) {j : ℤ} (lo : 2*first ≤ j) (hi : j ≤ 3*T S) :
    ∃ s, Scale S s ∧ 2*s ≤ j ∧ j < 4*s := by
  obtain ⟨s,a,b,c,d,e⟩ := find_scale h.top lo (by unfold first at lo; omega)
  exact ⟨s,⟨a,b,c⟩,d,e⟩

/-- False denotes the low end and true the high end. -/
structure Slot where
  high : Bool
  depth : ℤ
  deriving DecidableEq, Repr

structure Leaf where
  slot : Slot
  deficit : ℤ
  deriving DecidableEq, Repr

def Leaf.input (l : Leaf) : Slot := ⟨!l.slot.high, l.deficit-l.slot.depth⟩

def zero : Slot := ⟨false,0⟩
def one : Slot := ⟨true,2⟩

/-- The nonzero path vertex on the low side and the two ends of
the full interval. The corresponding deficits are 2 and 0. -/
def path : List Slot := [zero,⟨true,0⟩,⟨false,2⟩]

/-- Every deficit still to be paid by a provisional leaf. -/
def due (S : ℤ) : Finset ℤ := (Finset.Icc 1 (3*T S)).erase 2

theorem mem_due {j : ℤ} : j ∈ due S ↔ 1 ≤ j ∧ j ≤ 3*T S ∧ j ≠ 2 := by
  simp only [due,Finset.mem_erase,Finset.mem_Icc]
  tauto

/-- Offered positions ascend with the index. On the low side
choose a single congruence class modulo twelve in divided units. -/
def offer (s : ℤ) (high : Bool) (i : ℤ) : Slot :=
  ⟨high,if high then 2*(96*s/1000+1+i) else 2*(12*(154*s/12000+1+i)+3)⟩

def Offered (S : ℤ) (w : Slot) : Prop :=
  w = one ∨ ∃ s i, Scale S s ∧ cutoff ≤ s ∧ 0 ≤ i ∧ i < s/radix ∧ w = offer s w.high i

structure Window (s : ℤ) (w : Slot) : Prop where
  even : w.depth % 2 = 0
  residue : w.high = false → w.depth % 24 = 6
  low : w.high = false → 308*s ≤ 1000*w.depth ∧ 1000*w.depth ≤ 310*s
  high : w.high = true → 192*s ≤ 1000*w.depth ∧ 1000*w.depth ≤ 194*s

theorem offer_window {i : ℤ} (high : Bool) (large : cutoff ≤ s)
    (nonneg : 0 ≤ i) (bound : i < s / radix) : Window s (offer s high i) := by
  unfold cutoff radix at large
  unfold radix at bound
  cases high <;> constructor <;> simp [offer] <;> omega

theorem Window.limits {w : Slot} (h : Window s w) :
    192*s ≤ 1000*w.depth ∧ 1000*w.depth ≤ 310*s := by
  cases e : w.high
  · have := h.low e
    omega
  · have := h.high e
    omega

theorem Window.unique {w : Slot} (h : Window s w) (g : Window t w)
    (a : Scale S s) (b : Scale S t) : s = t := by
  have hs := a.pos
  have ht := b.pos
  have := h.limits
  have := g.limits
  rcases lt_trichotomy s t with e|e|e
  · have := a.dyad.gap b.dyad e
    omega
  · exact e
  · have := b.dyad.gap a.dyad e
    omega

#print axioms Large.scale
#print axioms offer_window

end Cut.ScaleHigh
