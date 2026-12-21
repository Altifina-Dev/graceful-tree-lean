import Cut.MixWeightSmooth

/-!
Test the three unchanged laws and either moved law against arbitrary
functions of a length. Their atoms are nonnegative and uniformly
small. All old lengths, including zero, are in the rank interval.
-/

noncomputable section
namespace Cut.MixWeight
open Finset

inductive Law
  | plain
  | paired
  | separate
  | moved (A : Trade) (i : Bool) (r : ℝ) (contact : Bool)

namespace Law

def test (H : ℤ) (f : ℤ → ℝ) : Law → ℝ
  | plain => base H f
  | paired => base H (fun x => f |H-1-x-x|)
  | separate => base H (fun x => base H (fun y => f |x-y|))
  | moved A i r c => A.eval H i r (fun x y => f (if c then y else |H-1-x-y|))

def mass (H : ℤ) (l : Law) (j : ℤ) := l.test H (hit j)

def Good : Law → Prop
  | moved _ _ r _ => 0 ≤ r ∧ 8*r ≤ 1
  | _ => True

variable {H k j : ℤ} {l : Law}

private theorem hit_cut (m : j ∈ ranks H) (k : ℤ) :
    ∑ y ∈ ranks H, hit y j * cut k y = cut k j := by
  simp [hit,ite_mul,m]

theorem cumulative (H k : ℤ) (l : Law) :
    prefixMass H (mass H l) k = l.test H (cut k) := by
  have one (w : ℤ → ℝ) (f : ℤ → ℤ) (b : ∀ x ∈ ranks H, f x ∈ ranks H) :
      ∑ y ∈ ranks H, (∑ x ∈ ranks H, w x * hit y (f x)) * cut k y =
      ∑ x ∈ ranks H, w x * cut k (f x) := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [← mul_sum,hit_cut (b x hx)]
  have two (w : ℤ → ℤ → ℝ) (f : ℤ → ℤ → ℤ)
      (b : ∀ x ∈ ranks H, ∀ y ∈ ranks H, f x y ∈ ranks H) :
      ∑ z ∈ ranks H, (∑ x ∈ ranks H, ∑ y ∈ ranks H, w x y * hit z (f x y)) * cut k z =
      ∑ x ∈ ranks H, ∑ y ∈ ranks H, w x y * cut k (f x y) := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    simp only [← sum_mul]
    exact one (w x) (f x) (b x hx)
  unfold prefixMass mass
  cases l with
  | plain => exact one (fun _ => 1/H) id (fun _ h => h)
  | paired =>
    apply one (fun _ => 1/H) (fun x => |H-1-x-x|)
    intro x hx
    simp only [mem_ranks,abs_eq_max_neg] at hx ⊢
    omega
  | separate =>
    simp only [test,base,mul_sum,← mul_assoc]
    apply two (fun _ _ => (1 : ℝ)/H*(1/H)) (fun x y => |x-y|)
    intro x hx y hy
    simp only [mem_ranks,abs_eq_max_neg] at hx hy ⊢
    omega
  | moved A i r c =>
    apply two (A.joint H i r) (fun x y => if c then y else |H-1-x-y|)
    intro x hx y hy
    simp only [mem_ranks,abs_eq_max_neg] at hx hy ⊢
    split <;> omega

theorem nonneg (g : l.Good) (h : 0 < H) (j : ℤ) : 0 ≤ mass H l j := by
  have z (x : ℤ) : 0 ≤ hit j x := by unfold hit; split <;> norm_num
  have u : 0 ≤ 1/(H : ℝ) := by positivity
  unfold mass
  cases l with
  | plain | paired =>
    simp only [test,base]
    apply sum_nonneg
    intro x _
    exact mul_nonneg u (z _)
  | separate =>
    simp only [test,base]
    apply sum_nonneg
    intro x _
    apply mul_nonneg u
    apply sum_nonneg
    intro y _
    exact mul_nonneg u (z _)
  | moved A i r c =>
    simp only [test,Trade.eval]
    apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    exact mul_nonneg (A.joint_nonneg i h g.1 g.2 x y) (z _)

theorem total (l : Law) (h : 0 < H) : ∑ j ∈ ranks H, mass H l j = 1 := by
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  have all (x : ℤ) (m : x ∈ ranks H) : cut H x = 1 := if_pos (mem_ranks.mp m).2
  have norm : ∑ _ ∈ ranks H, 1/(H : ℝ) = 1 := by
    rw [sum_const,nsmul_eq_mul,rank_card h.le]
    field_simp
  have same (x : ℤ) (m : x ∈ ranks H) (y : ℤ) (n : y ∈ ranks H) :
      cut H |H-1-x-y| = 1 ∧ cut H |x-y| = 1 := by
    rw [mem_ranks] at m n
    constructor <;> apply all <;> rw [mem_ranks,abs_eq_max_neg] <;> omega
  have eq : ∑ j ∈ ranks H, mass H l j = l.test H (cut H) := by
    rw [← cumulative,prefixMass]
    exact sum_congr rfl (fun x hx => by rw [all _ hx,mul_one])
  rw [eq]
  cases l with
  | plain =>
    exact (sum_congr rfl (fun x hx => by rw [all _ hx,mul_one])).trans norm
  | paired =>
    exact (sum_congr rfl (fun x hx => by simp only [(same _ hx _ hx).1,mul_one])).trans norm
  | separate =>
    unfold test base
    apply Eq.trans _ norm
    apply sum_congr rfl
    intro x hx
    dsimp only
    have q : ∑ y ∈ ranks H, 1/(H : ℝ) * cut H |x-y| = 1 :=
      (sum_congr rfl (fun y hy => by rw [(same _ hx _ hy).2,mul_one])).trans norm
    rw [q,mul_one]
  | moved A i r c =>
    unfold test Trade.eval
    apply Eq.trans _ norm
    apply sum_congr rfl
    intro x hx
    rw [← A.joint_row i r hx]
    apply sum_congr rfl
    intro y hy
    cases c <;> simp [all y hy,(same x hx y hy).1]

#print axioms cumulative
#print axioms total

end Law
end Cut.MixWeight
