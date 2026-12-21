import Cut.CountUpper
import Mathlib.Data.Nat.Find

/-!
The parameters of one tree and the growth hypotheses on an arbitrary
sequence. The shape and even the vertex type may vary with the index.
-/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

structure Example where
  V : Type u
  [finite : Fintype V]
  T : SimpleGraph V
  [dec : DecidableRel T.Adj]
  tree : T.IsTree
  N : ℕ
  order : Fintype.card V = N+1

attribute [instance] Example.finite Example.dec

namespace Example

variable (X : Example.{u})

def f := leaves X.T
def D := X.T.maxDegree
def m := skeletonEdges X.T
def e := X.f - X.D
def s (q : ℕ) := 1 + min q X.f
def G := total X.T
def Gq (q : ℕ) := budget X.T q
def A := alpha X.T

theorem size (hn : 2 ≤ X.N) :
    0 < X.m ∧ 2 ≤ X.f ∧ X.f ≤ X.m+1 ∧ X.m ≤ 2*X.f ∧ X.f ≤ X.N := by
  have hh : 2 ≤ Fintype.card X.V := by rw [X.order]; omega
  have hm := skeleton_pos X.tree hh
  have h := skeleton_bound X.tree hh
  have hf := (skeleton_counts X.tree hh).1
  have hc : leaves X.T ≤ X.N := by
    by_contra ht
    have hu : (Finset.univ.filter fun x => X.T.degree x = 1) = Finset.univ := by
      unfold leaves at ht
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,X.order]; omega
    have one (x : X.V) : X.T.degree x = 1 := (Finset.mem_filter.mp (hu.symm ▸
      Finset.mem_univ x : x ∈ Finset.univ.filter fun x => X.T.degree x = 1)).2
    have eq := X.T.sum_degrees_eq_twice_card_edges
    simp only [one,Finset.sum_const,Finset.card_univ,X.order,smul_eq_mul,mul_one] at eq
    have := X.tree.card_edgeFinset
    rw [X.order] at this
    omega
  unfold m f
  refine ⟨hm,leaves_ge_two X.tree hh,?_,by omega,hc⟩
  unfold skeletonEdges
  omega

theorem small_s (hn : 2 ≤ X.N) (q : ℕ) : 1 ≤ X.s q ∧ X.s q ≤ 3*X.m := by
  obtain ⟨_,_,_,_,_⟩ := X.size hn
  unfold s
  omega

theorem upper (hn : 2 ≤ X.N) :
    log X.G ≤ (X.N : ℝ)/2 * log ((X.f : ℝ)*X.N) + 19*X.N :=
  upper_total X.tree X.order hn

theorem upper_q (hn : 2 ≤ X.N) {q : ℕ} (hq : q ≤ X.N) :
    log (X.Gq q) ≤ (X.N : ℝ)/2 * log (scale X.N X.f X.D q) + 19*X.N :=
  upper_budget X.tree X.order hn hq

end Example

def Sparse (X : ℕ → Example.{u}) : Prop :=
  Tendsto (fun n => (X n).N) atTop atTop ∧
  Tendsto (fun n => ((X n).f : ℝ) / (X n).N) atTop (𝓝 0)

def Allows (X : ℕ → Example.{u}) (q : ℕ → ℕ) : Prop :=
  Sparse X ∧ (∀ᶠ n in atTop, q n ≤ (X n).N) ∧
  Tendsto (fun n => ((X n).f : ℝ)^2 / ((X n).N * (1+(q n : ℝ)))) atTop (𝓝 0)

variable {X : ℕ → Example.{u}} {q : ℕ → ℕ}

theorem Sparse.large (h : Sparse X) : ∀ᶠ n in atTop, 2 ≤ (X n).N :=
  h.1.eventually (eventually_ge_atTop _)

theorem Sparse.log_large (h : Sparse X) :
    Tendsto (fun n => log ((X n).N : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.1)

theorem Sparse.total (h : Sparse X) : Allows X (fun n => (X n).f) := by
  refine ⟨h,h.large.mono (fun n hn => ((X n).size hn).2.2.2.2),?_⟩
  apply tendsto_const_nhds.squeeze' h.2
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [h.large] with i hi
  have hn : (0 : ℝ) < (X i).N := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith only [mul_nonneg hn.le (Nat.cast_nonneg (α := ℝ) (X i).f)]

#print axioms Example.size
#print axioms Sparse.total

end Cut.Count
