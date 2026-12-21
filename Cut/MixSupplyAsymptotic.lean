import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Quantify over one sequence of finite trees. An eventual assertion may
be intersected with any finite list of other eventual assertions.
A dichotomy can be fixed first and all its accuracy parameters later.
-/

namespace Cut.MixSupply
open Filter Finset

noncomputable abbrev U := hyperfilter ℕ

def Tiny (N x : ℕ → ℕ) := ∀ d : ℕ, ∀ᶠ i in U, d*x i < N i

def Linear (N x : ℕ → ℕ) := ∃ d : ℕ, ∀ᶠ i in U, N i ≤ d*x i

def Grows (x : ℕ → ℕ) := ∀ d : ℕ, ∀ᶠ i in U, d ≤ x i

variable {N x y z : ℕ → ℕ}

theorem eventually_ge (d : ℕ) : ∀ᶠ i in U, d ≤ i :=
  (eventually_ge_atTop d).filter_mono Nat.hyperfilter_le_atTop

theorem decide_eventually (p : ℕ → Prop) : (∀ᶠ i in U, p i) ∨ ∀ᶠ i in U, ¬p i :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall (fun _ => Classical.em _))

theorem tiny_or_linear (N x : ℕ → ℕ) : Tiny N x ∨ Linear N x := by
  refine or_iff_not_imp_right.mpr ?_
  intro h d
  exact (decide_eventually (fun i => N i ≤ d*x i)).resolve_left (fun g => h ⟨d,g⟩)
    |>.mono (fun _ => lt_of_not_ge)

theorem Tiny.not_linear (a : Tiny N x) : ¬ Linear N x := by
  rintro ⟨d,h⟩
  obtain ⟨_,l,t⟩ := ((a d).and h).exists
  exact l.not_ge t

theorem Linear.not_tiny (a : Linear N x) : ¬ Tiny N x := fun h => h.not_linear a

theorem Grows.mono (a : Grows x) (le : ∀ᶠ i in U, x i ≤ y i) : Grows y :=
  fun d => ((a d).and le).mono (fun _ h => h.1.trans h.2)

theorem Grows.const (a : Grows N) (k : ℕ) : Tiny N (fun _ => k) :=
  fun d => a (d*k+1)

theorem Tiny.mono (a : Tiny N x) (le : ∀ᶠ i in U, y i ≤ x i) : Tiny N y :=
  fun d => ((a d).and le).mono (fun _ h =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ h.2) h.1)

theorem Tiny.mul (a : Tiny N x) (k : ℕ) : Tiny N (fun i => k*x i) := by
  intro d
  exact (a (d*k)).mono fun _ h => by rwa [Nat.mul_assoc] at h

theorem Tiny.add (a : Tiny N x) (b : Tiny N y) : Tiny N (fun i => x i + y i) := by
  intro d
  refine ((a (2*d)).and (b (2*d))).mono ?_
  intro i h
  rw [Nat.mul_add]
  rw [Nat.mul_assoc,Nat.mul_assoc] at h
  omega

theorem Linear.mono (a : Linear N x) (le : ∀ᶠ i in U, x i ≤ y i) : Linear N y := by
  obtain ⟨d,h⟩ := a
  exact ⟨d,(h.and le).mono fun _ g => g.1.trans (Nat.mul_le_mul_left _ g.2)⟩

theorem Linear.of_mul (a : Linear N x) (k : ℕ)
    (le : ∀ᶠ i in U, x i ≤ k*y i) : Linear N y := by
  obtain ⟨d,h⟩ := a
  refine ⟨d*k,(h.and le).mono fun _ g => ?_⟩
  rw [Nat.mul_assoc]
  exact g.1.trans (Nat.mul_le_mul_left _ g.2)

theorem Linear.keep (a : Linear N x) (b : Tiny N y)
    (le : ∀ᶠ i in U, x i ≤ y i + z i) : Linear N z := by
  apply (tiny_or_linear N z).resolve_left
  intro small
  exact a.not_tiny ((b.add small).mono le)

theorem Linear.sub (a : Linear N x) (b : Tiny N y) : Linear N (fun i => x i - y i) :=
  a.keep b (Eventually.of_forall (fun _ => by omega))

theorem Linear.or (a : Linear N x) (le : ∀ᶠ i in U, x i ≤ y i + z i) :
    Linear N y ∨ Linear N z :=
  (tiny_or_linear N y).elim (fun b => .inr (a.keep b le)) Or.inl

theorem Linear.grows (a : Linear N x) (b : Grows N) : Grows x := by
  obtain ⟨d,h⟩ := a
  intro k
  refine (h.and (b (d*k+1))).mono ?_
  intro i e
  by_contra! hsmall
  have := Nat.mul_le_mul_left d hsmall.le
  omega

theorem Linear.self (N : ℕ → ℕ) : Linear N N :=
  ⟨1,Eventually.of_forall (fun _ => by simp)⟩

#print axioms tiny_or_linear
#print axioms Linear.keep

end Cut.MixSupply
