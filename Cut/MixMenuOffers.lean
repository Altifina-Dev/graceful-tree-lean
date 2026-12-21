import Mathlib.Data.Fintype.BigOperators
import Cut.PickMenuProduct

/-!
A finite menu has a named outcome for each bid and one residual outcome.
A joint test prescribes one outcome on each of a set of coordinates.
-/

namespace Cut.MixMenu

open Finset Pick
open scoped Classical
noncomputable section

variable {X I A : Type*}

def hit (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem hit_true {P : Prop} (p : P) : hit P = 1 := if_pos p
@[simp] theorem hit_false {P : Prop} (p : ¬P) : hit P = 0 := if_neg p

theorem hit_and (P Q : Prop) : hit (P ∧ Q) = hit P * hit Q := by
  by_cases p : P <;> simp [p]

def prob (u : Law A) (f : A → Prop) := u.avg fun x => hit (f x)

theorem prob_ext (u : Law A) (f g : A → Prop)
    (h : ∀ x ∈ u.supp, f x ↔ g x) : prob u f = prob u g :=
  u.avg_congr fun x hx => congrArg hit (propext (h x hx))

theorem prob_bounds (u : Law A) (f : A → Prop) :
    0 ≤ prob u f ∧ prob u f ≤ 1 := by
  constructor
  · exact u.avg_nonneg (by intro a _; unfold hit; split <;> norm_num)
  exact u.avg_le (by intro a _; unfold hit; split <;> norm_num)

variable [Fintype X]

structure Offer (X : Type*) [Fintype X] where
  weight : X → ℝ
  pos : ∀ x, 0 ≤ weight x
  cap : ∑ x, weight x ≤ 1

def Offer.law (a : Offer X) : Law (Option X) where
  mass
    | none => 1 - ∑ x, a.weight x
    | some x => a.weight x
  supp := univ
  nonneg x _ := by
    cases x
    · exact sub_nonneg.mpr a.cap
    exact a.pos _
  norm := by
    rw [Fintype.sum_option]
    dsimp
    ring

theorem Offer.exact (a : Offer X) (x : X) :
    prob a.law (fun y => y = some x) = a.weight x := by
  unfold prob Law.avg
  rw [sum_eq_single (some x)]
  · simp [law]
  · intro j _ hj
    simp [hj]
  · simp [law]

def Offer.single (x : X) (q : ℝ) (h : 0 ≤ q) (hq : q ≤ 1) : Offer X where
  weight z := if z = x then q else 0
  pos z := by split <;> first | exact h | exact le_rfl
  cap := by simpa using hq

variable [DecidableEq I] [Fintype I]

def pass (s : Finset I) (v : I → A) (x : I → A) := ∀ i ∈ s, x i = v i

theorem joint (p : I → Law A) (s : Finset I) (v : I → A) :
    prob (menus p) (pass s v) =
      ∏ i ∈ s, prob (p i) (fun y => y = v i) := by
  let f (i : I) (x : I → A) := hit (x i = v i)
  have byIndex (i) : Depends p {i} (f i) := by
    intro x _ y _ h
    unfold f
    rw [h i (mem_singleton_self _)]
  have split (x : I → A) : hit (pass s v x) = ∏ i ∈ s, f i x := by
    by_cases h : pass s v x
    · exact (hit_true h).trans (prod_eq_one fun i hi => hit_true (h i hi)).symm
    rw [hit_false h]
    unfold pass at h
    push Not at h
    obtain ⟨i,hi,ne⟩ := h
    exact (prod_eq_zero hi (show f i x = 0 from hit_false ne)).symm
  unfold prob
  simp_rw [split]
  rw [menus_prod p s (fun i => {i}) f (fun i _ => byIndex i)
    (fun i _ j _ h => by simpa using Ne.symm h)]
  exact prod_congr rfl fun i _ => menus_single p i (fun y => hit (y = v i))

#print axioms joint

end
end Cut.MixMenu
