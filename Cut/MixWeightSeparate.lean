import Cut.MixWeightTraces

/-! Sum the costs of ordered witnesses using the component
partition. The independent pairs require a single factor of
the component size in the final bound. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

variable [Fintype C] [DecidableEq C]

theorem traces_total :
    ∑ i, (P.traces i).card = Fintype.card V + P.s.card := by
  have v := sum_fiberwise_of_maps_to (s := (univ : Finset V)) (t := univ)
    (fun x _ => mem_univ (P.L.comp x)) (fun _ => (1 : ℕ))
  have a := sum_fiberwise_of_maps_to (s := P.s) (t := univ)
    (fun g _ => mem_univ (P.L.comp g.left)) (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at v a
  simp only [traces,card_disjSum,sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply Eq.trans _ v
    exact sum_congr rfl fun i _ => congrArg card (by ext; simp [P.mem_block])
  · apply Eq.trans _ a
    exact sum_congr rfl fun i _ => congrArg card (by ext; simp [P.mem_arcs])

def independentCost (c : ℝ) (k : ℕ) :=
  (Fintype.card V + (P.s.card : ℝ)) * (2*k * P.jointCost c)

variable [DecidableEq W] [Fintype J] [DecidableEq J]

theorem weight_bound {A : Type*} (i : C) (s : Finset A) {F : Result V W → Prop}
    (G : A → Result V W → Prop) {t : ℝ}
    (h : ∀ z ∈ P.rows i, F z → ∃ a ∈ s, G a z)
    (b : ∀ a ∈ s, P.weight i (G a) ≤ t) :
    P.weight i F ≤ s.card*t := by
  apply le_trans (P.weight_cover i s G h)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum b

theorem component_numeric {k : ℕ} (size : P.Bounded k) (i : C)
    (F : Result V W → Prop) (j : ℤ)
    (h : ∀ z ∈ P.rows i, F z → ∃ a ∈ P.traces i, P.shows a j z) :
    P.weight i F ≤ 2*k * P.singleCost := by
  apply le_trans (P.weight_bound i (P.traces i) (fun a => P.shows a j) h
    (fun _ m => P.single_trace i m j))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.traces_bound size i) P.single_nonneg

def separate (i : C) (j l : ℤ) (z : Result V W) :=
  ∃ a ∈ P.traces i, ∃ b ∈ P.traces i, AllowedPair (fun _ => ∅) a b ∧
    P.shows a j z ∧ P.shows b l z

theorem separate_weight {c : ℝ} (rate : Rate P.d P.D (Fintype.card W) c)
    {k : ℕ} (size : P.Bounded k) (i : C) (j l : ℤ) :
    P.weight i (P.separate i j l) ≤ (P.traces i).card * (2*k * P.jointCost c) := by
  let s := (P.traces i ×ˢ P.traces i).filter (fun p => AllowedPair (fun _ => ∅) p.1 p.2)
  apply le_trans (P.weight_bound i s (fun p z => P.shows p.1 j z ∧ P.shows p.2 l z)
    (t := P.jointCost c) ?_ ?_)
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (P.joint_nonneg _)
    have h : s.card ≤ (P.traces i).card * (2*k) :=
      (card_filter_le _ _).trans (by
        rw [card_product]
        exact Nat.mul_le_mul_left _ (P.traces_bound size i))
    exact_mod_cast h
  · rintro z _ ⟨a,ma,b,mb,n,t⟩
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,n⟩,t⟩
  · intro p hp
    obtain ⟨e,n⟩ := mem_filter.mp hp
    exact P.separate_trace rate i (mem_product.mp e).1 (mem_product.mp e).2 n j l

theorem separate_total {c : ℝ} (rate : Rate P.d P.D (Fintype.card W) c)
    {k : ℕ} (size : P.Bounded k) (j l : ℤ) :
    ∑ i, P.weight i (P.separate i j l) ≤ P.independentCost c k := by
  apply le_trans (sum_le_sum (fun i _ => P.separate_weight rate size i j l))
  rw [← sum_mul,← Nat.cast_sum,P.traces_total,Nat.cast_add]
  exact le_rfl

#print axioms separate_total
end Plan

end Cut.MixWeight
