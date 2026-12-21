import Cut.PickProduct

/-!
Finite probability laws. All conditions on the mass function and on
comparisons of integrands concern only the specified support.
-/

namespace Cut.Pick

open Finset
noncomputable section

structure Law (A : Type*) where
  mass : A → ℝ
  supp : Finset A
  nonneg : ∀ a ∈ supp, 0 ≤ mass a
  norm : ∑ a ∈ supp, mass a = 1

namespace Law

variable {A J : Type*} (p : Law A)

def avg (f : A → ℝ) := ∑ a ∈ p.supp, p.mass a * f a

@[simp] theorem avg_const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,p.norm,one_mul]

theorem avg_add (f g : A → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : A → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (f : A → ℝ) (c : ℝ) :
    p.avg (fun x => f x * c) = p.avg f * c := by
  simp only [avg,sum_mul,mul_assoc]

theorem avg_const_mul (c : ℝ) (f : A → ℝ) :
    p.avg (fun x => c * f x) = c * p.avg f := by
  rw [mul_comm c,← avg_mul]
  simp only [mul_comm c]

theorem avg_sum (s : Finset J) (f : A → J → ℝ) :
    p.avg (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, p.avg (fun x => f x j) := by
  simp only [avg,mul_sum]
  exact Finset.sum_comm

theorem avg_congr {f g : A → ℝ} (h : ∀ x ∈ p.supp, f x = g x) : p.avg f = p.avg g :=
  sum_congr rfl fun x hx => by rw [h x hx]

theorem avg_mono {f g : A → ℝ} (h : ∀ x ∈ p.supp, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (p.nonneg x hx)

theorem avg_le {f : A → ℝ} {c : ℝ} (h : ∀ x ∈ p.supp, f x ≤ c) : p.avg f ≤ c :=
  (p.avg_mono (g := fun _ => c) h).trans_eq (p.avg_const c)

theorem le_avg {f : A → ℝ} {c : ℝ} (h : ∀ x ∈ p.supp, c ≤ f x) : c ≤ p.avg f :=
  (p.avg_const c).symm.trans_le (p.avg_mono (f := fun _ => c) h)

theorem avg_nonneg {f : A → ℝ} (h : ∀ x ∈ p.supp, 0 ≤ f x) : 0 ≤ p.avg f := p.le_avg h

theorem nonempty : p.supp.Nonempty := by
  by_contra e
  have h := p.norm
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at h
  exact zero_ne_one h

theorem exists_le_avg (f : A → ℝ) : ∃ x ∈ p.supp, f x ≤ p.avg f := by
  obtain ⟨x,hx,h⟩ := Finset.exists_min_image p.supp f p.nonempty
  exact ⟨x,hx,p.le_avg h⟩

theorem abs_avg_sub_le {f : A → ℝ} {c d : ℝ} (h : ∀ x ∈ p.supp, |f x - c| ≤ d) :
    |p.avg f - c| ≤ d := by
  rw [abs_le]
  constructor
  · have := p.le_avg (c := c-d) (f := f) (fun x hx => by linarith [(abs_le.mp (h x hx)).1])
    linarith
  · have := p.avg_le (c := c+d) (f := f) (fun x hx => by linarith [(abs_le.mp (h x hx)).2])
    linarith

end Law

#print axioms Law.exists_le_avg

end
end Cut.Pick
