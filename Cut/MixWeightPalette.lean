import Cut.MixWeightPlan

/-! Legal middle labels exclude the fixed labels, translated
contact bills and two translates for each previous neighbor. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def across (s : Finset ℤ) (b : ℤ) :=
  s.image (fun d => b+d) ∪ s.image (fun d => b-d)

theorem across_card (s : Finset ℤ) (b : ℤ) : (across s b).card ≤ 2*s.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem across_mem {s : Finset ℤ} {a b : ℤ} (h : |a-b| ∈ s) : a ∈ across s b := by
  rw [across,mem_union]
  rcases le_total b a with t|t
  · exact Or.inl (mem_image.mpr ⟨_,h,by rw [abs_of_nonneg (by omega)]; omega⟩)
  exact Or.inr (mem_image.mpr ⟨_,h,by rw [abs_of_nonpos (by omega)]; omega⟩)

theorem count_excluded {I : Type*} (s : Finset I) (f : I → Finset ℤ) {a b : ℕ}
    (sz : s.card ≤ a) (c : ∀ i, (f i).card ≤ b) : (s.biUnion f).card ≤ a*b := by
  apply card_biUnion_le.trans
  have m := sum_le_sum (s := s) (fun i _ => c i)
  rw [sum_const,smul_eq_mul] at m
  exact m.trans (Nat.mul_le_mul_right _ sz)

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def excluded (q : State V W path) (x : V) :=
  P.fixed.labels ∪
  (contactsAt P.s x).biUnion (fun c => P.fixed.bills.image (fun a => c+a)) ∪
  (P.prev q.raw x).biUnion (fun y => across P.forbidden (q.label y))

def palette (q : State V W path) (x : V) :=
  Ico (P.d.H/3) (2*P.d.H/3) \ P.excluded q x

theorem palette_safe {q : State V W path} {x : V} {a : ℤ}
    (h : a ∈ P.palette q x) : P.Safe q x a := by
  obtain ⟨i,n⟩ := mem_sdiff.mp h
  obtain ⟨l,u⟩ := mem_Ico.mp i
  have t := P.fixed.short
  have g := P.K.enough
  simp only [excluded,mem_union] at n
  refine ⟨mem_ranks.mpr ⟨by omega,by omega⟩,fun e => n (Or.inl (Or.inl e)),?_,?_⟩
  · intro c hc
    have := P.near hc
    refine ⟨by omega,fun z => n (Or.inl (Or.inr ?_))⟩
    exact mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨_,z,by omega⟩⟩
  intro y hy k
  exact n (Or.inr (mem_biUnion.mpr ⟨y,hy,across_mem k⟩))

theorem excluded_card (q : State V W path) (x : V) :
    (P.excluded q x).card ≤ P.fixed.labels.card + P.fixed.bills.card +
      2*(2*(P.fixed.bills.card+1)) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add le_rfl
    simpa only [one_mul] using count_excluded (contactsAt P.s x)
      (fun c => P.fixed.bills.image (fun a => c+a)) (b := P.fixed.bills.card)
      (P.order.contact x) (fun _ => card_image_le)
  exact count_excluded _ _ (P.prev_size _ _) (fun y =>
    (across_card _ _).trans (Nat.mul_le_mul_left _ (card_insert_le _ _)))

theorem palette_card (q : State V W path) (x : V) :
    P.d.H ≤ 6*((P.palette q x).card : ℤ) := by
  have b := P.excluded_card q x
  have s := P.fixed.sparse
  have m : (Ico (P.d.H/3) (2*P.d.H/3)).card ≤ (P.palette q x).card +
      (P.excluded q x).card := card_le_card_sdiff_add_card
  rw [Int.card_Ico] at m
  omega

def fresh (q : State V W path) (x : V) : Pick.Law ℤ where
  supp := P.palette q x
  mass _ := 1/((P.palette q x).card : ℝ)
  nonneg _ _ := by positivity
  norm := by
    have := P.palette_card q x
    have := P.d.h
    have t : 0 < (P.palette q x).card := by omega
    rw [sum_const,nsmul_eq_mul]
    field_simp

theorem fresh_mass (q : State V W path) (x : V) (a : ℤ) :
    (P.fresh q x).mass a ≤ 6/(P.d.H : ℝ) := by
  have b := P.palette_card q x
  have := P.d.h
  have t : 0 < (P.palette q x).card := by omega
  rw [fresh]
  dsimp only
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast b

#print axioms palette_safe
#print axioms fresh_mass
end Plan

end Cut.MixWeight
