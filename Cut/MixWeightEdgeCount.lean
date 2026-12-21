import Cut.MixWeightSetup
import Cut.MixCloseArcs
import Cut.MixOpenMiss

/-! The mobile edge count can be read from the original tree.
Adding the omitted vertices one by one costs at most their total
degree. The high degrees of the fixed vertices do not enter. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


open G57 MixSupply Slice MixOpen
variable {T : Tree} {P m : Finset T.V} {M S a b : ℕ}

theorem arcs_added (T : Tree) (A B : Finset T.V) :
    (arcs T.R (A ∪ B)).card ≤ (arcs T.R A).card + T.mass B := by
  induction B using Finset.induction_on with
  | empty => simp [Tree.mass]
  | @insert x B hx ih =>
    rw [union_insert,Tree.mass,sum_insert hx]
    unfold Tree.mass at ih
    by_cases h : x ∈ A ∪ B
    · rw [insert_eq_of_mem h]
      omega
    rw [MixClose.arcs_count h]
    have := MixClose.near_degree T (A ∪ B) x
    omega

def regularEdges (T : Tree) (P m : Finset T.V) :=
  arcs T.R (P ∪ m) \ arcs T.R P

theorem regular_count (h : Loss T P m a b) :
    T.size ≤ (regularEdges T P m).card + P.card + b + 1 ∧
    (regularEdges T P m).card ≤ T.size := by
  have t := arcs_added T (P ∪ m) (omitted T P m)
  rw [omitted,union_compl,MixClose.arcs_size] at t
  have g : T.mass (P ∪ m)ᶜ ≤ b := h.mass
  have k := card_le_card (arcs_sub T.R P)
  have f := card_le_card (arcs_sub T.R (P ∪ m))
  have e : (P ∪ m).card ≤ T.size := card_le_univ _
  rw [regularEdges,card_sdiff_of_subset (arcs_mono T.R subset_union_left)]
  omega

variable {J C W : Type*} [Fintype W] {path : Bool} (Q : Core ↥m J C W path)
variable {d l : ℕ} {α τ ε : ℝ}

theorem core_ratios (size : T.size = M+S+1) (loss : Loss T P m a b)
    (edges : Q.s.card = (regularEdges T P m).card)
    (gap : (S : ℝ) ≤ ε*(M+1)) (spent : (P.card : ℝ)+b+1 ≤ ε*(M+1))
    (p : 0 < α) (t : α ≤ 1) (w : 0 < τ) (tiny : 384*d*τ ≤ α^2)
    (supply : 2*α*(M+1) ≤ (l : ℝ))
    (windows : τ/2*(M+1) ≤ (Fintype.card W : ℝ) ∧ (Fintype.card W : ℝ) ≤ τ*(M+1)) :
    Q.Ratios (M+1) d l α τ ε := by
  have n := Nat.cast_inj (R := ℝ) |>.mpr size
  have x := Nat.cast_le (α := ℝ) |>.mpr (regular_count loss).1
  have y := Nat.cast_le (α := ℝ) |>.mpr (regular_count loss).2
  have m' : (Fintype.card ↥m : ℝ) ≤ T.size := Nat.cast_le.mpr
    ((Fintype.card_coe m).le.trans (card_le_univ _))
  refine ⟨by omega,p,t,w,tiny,?_,?_,?_,?_⟩
  · simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using supply
  · simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using windows
  · push_cast at n ⊢
    linarith only [m',gap,n]
  rw [edges]
  push_cast at n x ⊢
  constructor
  · linarith only [spent,x,n,Nat.cast_nonneg (α := ℝ) S]
  linarith only [gap,y,n]

#print axioms core_ratios

end Cut.MixWeight
