import Cut.MixMenuOffers
import Mathlib.Data.Fintype.Sum

/-!
Each resource chooses at most one applicant. The applicant's private
coin then gives it its exact requested probability. This works even
when a single application asks for a full packet.
-/

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

structure Scheme (X R : Type*) [Fintype X] (b d : ℕ) where
  ask : X → Finset R
  target : X → ℝ
  pos : 1 ≤ d
  width : ∀ a, (ask a).card ≤ b
  degree : ∀ r, (univ.filter (fun a => r ∈ ask a)).card ≤ d
  lo : ∀ a, 0 ≤ target a
  hi : ∀ a, target a * (d : ℝ)^b ≤ 1

namespace Scheme

variable {X R : Type*} [Fintype X] {b d : ℕ} (s : Scheme X R b d)

def boost (a : X) := s.target a * (d : ℝ)^(s.ask a).card

theorem boost_ok (a : X) : 0 ≤ s.boost a ∧ s.boost a ≤ 1 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast s.pos
  exact ⟨mul_nonneg (s.lo _) (by positivity),
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (s.width a)) (s.lo _)).trans (s.hi a)⟩

def shared (r : R) : Offer X where
  weight a := if r ∈ s.ask a then (d : ℝ)⁻¹ else 0
  pos a := by split <;> positivity
  cap := by
    have hd : (0 : ℝ) < d := by exact_mod_cast s.pos
    rw [← sum_filter,sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one hd]
    exact_mod_cast s.degree r

def plan : X ⊕ R → Offer X
  | .inl a => Offer.single a (s.boost a) (s.boost_ok a).1 (s.boost_ok a).2
  | .inr r => s.shared r

def laws (i : X ⊕ R) := (s.plan i).law

def watch (a : X) : Finset (X ⊕ R) :=
  insert (.inl a) ((s.ask a).image Sum.inr)

def win (a : X) := pass (s.watch a) (fun _ => some a)

@[simp] theorem priv (a x : X) : Sum.inl x ∈ s.watch a ↔ x = a := by
  simp [watch]

@[simp] theorem pub (a : X) (r : R) : Sum.inr r ∈ s.watch a ↔ r ∈ s.ask a := by
  simp [watch]

theorem watch_size (a : X) : (s.watch a).card ≤ b+1 := by
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (s.width _)) 1)

theorem disjoint {a c : X} (ne : a ≠ c) (h : Disjoint (s.ask a) (s.ask c)) :
    Disjoint (s.watch a) (s.watch c) := by
  refine disjoint_left.mpr ?_
  rintro (x|r) m l
  · exact ne (((s.priv _ _).mp m).symm.trans ((s.priv _ _).mp l))
  exact disjoint_left.mp h ((s.pub _ _).mp m) ((s.pub _ _).mp l)

theorem exclusive {a c : X} {x : X ⊕ R → Option X} (h : s.win a x) (g : s.win c x)
    (ne : a ≠ c) : Disjoint (s.ask a) (s.ask c) := by
  refine disjoint_left.mpr fun r hr hl => ne (Option.some.inj ?_)
  exact (h (.inr r) ((s.pub _ _).mpr hr)).symm.trans (g (.inr r) ((s.pub _ _).mpr hl))

variable [Fintype R]

theorem chance (a : X) : prob (menus s.laws) (s.win a) = s.target a := by
  unfold win
  rw [joint]
  simp_rw [laws,Offer.exact]
  unfold watch
  rw [prod_insert (by simp),prod_image (by exact Sum.inr_injective.injOn)]
  have privWeight : (s.plan (.inl a)).weight a = s.boost a := by simp [plan,Offer.single]
  have pubWeight (r : R) (h : r ∈ s.ask a) :
      (s.plan (.inr r)).weight a = (d : ℝ)⁻¹ := by simp [plan,shared,h]
  rw [privWeight,prod_congr rfl pubWeight,prod_const,inv_pow,boost,mul_assoc]
  have hd : (0 : ℝ) < d := by exact_mod_cast s.pos
  rw [mul_inv_cancel₀ (by positivity),mul_one]

#print axioms chance

end Scheme
end
end Cut.MixMenu
