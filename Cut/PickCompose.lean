import Cut.PickConcLaw

/-!
Composing finite laws. A support may include outcomes of zero weight.
-/

namespace Cut.Pick.Law
open Finset
open scoped Classical
noncomputable section

variable {A B : Type*}

def point (x : A) : Law A where
  supp := {x}
  mass _ := 1
  nonneg _ _ := zero_le_one
  norm := by simp

@[simp] theorem avg_point (x : A) (f : A → ℝ) :
    (point x).avg f = f x := by simp [avg,point]

variable (p : Law A) (f : A → Law B)

private def kernel (y : B) :=
  ∑ x ∈ p.supp, p.mass x * if y ∈ (f x).supp then (f x).mass y else 0

private theorem kernels (g : B → ℝ) :
    ∑ y ∈ p.supp.biUnion (fun x => (f x).supp), kernel p f y * g y =
      p.avg (fun x => (f x).avg g) := by
  simp only [kernel,sum_mul,avg]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  have sub : (f x).supp ⊆ p.supp.biUnion (fun x => (f x).supp) :=
    fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
  apply Eq.trans (sum_subset sub ?_).symm
  · apply sum_congr rfl
    intro y hy
    rw [if_pos hy,mul_assoc]
  intro y _ hy
  rw [if_neg hy,mul_zero,zero_mul]

def bind : Law B where
  supp := p.supp.biUnion fun x => (f x).supp
  mass := kernel p f
  nonneg y _ := by
    apply sum_nonneg
    intro x hx
    apply mul_nonneg (p.nonneg x hx)
    split
    · next hy => exact (f x).nonneg y hy
    exact le_rfl
  norm := by simpa using kernels p f (fun _ => 1)

@[simp] theorem avg_bind (g : B → ℝ) :
    (p.bind f).avg g = p.avg (fun x => (f x).avg g) := kernels p f g

theorem mem_bind {y : B} :
    y ∈ (p.bind f).supp ↔ ∃ x ∈ p.supp, y ∈ (f x).supp := mem_biUnion

def map (p : Law A) (g : A → B) : Law B := p.bind (fun x => point (g x))

@[simp] theorem avg_map (g : A → B) (h : B → ℝ) :
    (p.map g).avg h = p.avg (fun x => h (g x)) := by simp [map]

theorem mem_map {g : A → B} {y : B} :
    y ∈ (p.map g).supp ↔ ∃ x ∈ p.supp, g x = y := by
  rw [map,mem_bind]
  simp [point,eq_comm]

end
end Cut.Pick.Law
