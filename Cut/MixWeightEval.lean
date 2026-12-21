import Cut.MixWeightJoint

/-! Any test of one old and one new rank decomposes into its
unchanged value and the net flow of the sampled transitions. -/

noncomputable section
namespace Cut.MixWeight
open Finset

def cut (k x : ℤ) : ℝ := if x < k then 1 else 0

def base (H : ℤ) (f : ℤ → ℝ) := ∑ x ∈ ranks H, 1/(H : ℝ) * f x

variable {H : ℤ}

private theorem push (s : Finset ℤ) (w : ℤ → ℝ) (g : ℤ → ℤ)
    (m : ∀ n ∈ s, g n ∈ ranks H) (f : ℤ → ℝ) :
    ∑ y ∈ ranks H, (∑ n ∈ s with g n = y, w n) * f y =
      ∑ n ∈ s, w n * f (g n) := by
  rw [← sum_fiberwise_of_maps_to m]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  exact sum_congr rfl (fun n hn => by rw [(mem_filter.mp hn).2])

theorem cut_sum (f : ℤ → ℤ) (k : ℤ) :
    ∑ n ∈ samples H, weight H n * cut k (f n) = below H f k := by
  simp [below,sum_filter,cut]

namespace Trade

def eval (A : Trade) (H : ℤ) (i : Bool) (r : ℝ) (f : ℤ → ℤ → ℝ) :=
  ∑ x ∈ ranks H, ∑ y ∈ ranks H, A.joint H i r x y * f x y

variable (A : Trade) (H : ℤ) (i : Bool) (r : ℝ)

private theorem push_flow (f : ℤ → ℤ → ℝ) :
    (∑ x ∈ ranks H, ∑ y ∈ ranks H, A.flow H i x y * f x y) =
      ∑ n ∈ samples H, weight H n * f (A.rank H i n) (A.rank H (!i) n) := by
  rw [← sum_fiberwise_of_maps_to (fun n hn => A.fits i (H := H) (n := n) hn)]
  apply sum_congr rfl
  intro x _
  let s := (samples H).filter (fun n => A.rank H i n = x)
  have m (n : ℤ) (hn : n ∈ s) := A.fits (!i) (mem_filter.mp hn).1
  unfold flow
  simp only [← filter_filter]
  rw [push s (weight H) _ m (f x)]
  exact sum_congr rfl (fun n hn => by rw [(mem_filter.mp hn).2])

theorem evaluate (f : ℤ → ℤ → ℝ) :
    A.eval H i r f = base H (fun x => f x x) + r *
      ((∑ n ∈ samples H, weight H n * f (A.rank H i n) (A.rank H (!i) n)) -
       (∑ n ∈ samples H, weight H n * f (A.rank H i n) (A.rank H i n))) := by
  have diag (x : ℤ) (hx : x ∈ ranks H) :
      ∑ y ∈ ranks H, (if x = y then A.hold H i r x else 0) * f x y =
        A.hold H i r x * f x x := by
    simp [ite_mul,hx]
  have pre :
      ∑ x ∈ ranks H, (A.hold H i r x) * f x x = base H (fun x => f x x) -
        r * ∑ n ∈ samples H, weight H n * f (A.rank H i n) (A.rank H i n) := by
    simp only [hold,atom,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,base]
    rw [push (samples H) (weight H) _ (fun n hn => A.fits i (n := n) hn) (fun x => f x x)]
  rw [eval]
  simp only [joint,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  rw [sum_congr rfl diag,pre,push_flow]
  ring

theorem mobile (k : ℤ) :
    A.eval H i r (fun x y => cut k |H-1-x-y|) =
      base H (fun x => cut k |H-1-x-x|) +
        r * (below H (A.after H) k - below H (A.before H i) k) := by
  rw [evaluate]
  simp only [updated]
  rw [cut_sum,cut_sum]
  rfl

theorem contact (k : ℤ) :
    A.eval H i r (fun _ y => cut k y) =
      base H (cut k) + r * (below H (A.rank H (!i)) k - below H (A.rank H i) k) := by
  rw [evaluate,cut_sum,cut_sum]

#print axioms mobile
#print axioms contact

end Trade
end Cut.MixWeight
