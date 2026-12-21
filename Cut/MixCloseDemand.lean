import Cut.MixCloseParity

/-!
The target of the exact reserve consists of the still pending
anchors together with the unused label and length sets. Pairs
of translated ends change each parity sum by an even amount.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

def headList (B : Board T) (path : Bool) (W : Finset (Window T)) :=
  W.toList.map (Window.anchor B path)

def demand (B : Board T) (path : Bool) (W : Finset (Window T)) (X S M : ℕ) :=
  headList B path W ++ (B.labelsLeft X S M).toList.map Asset.label ++
    (B.feesLeft S M).toList.map Asset.length

def target (B : Board T) (path : Bool) (W : Finset (Window T)) (X S M : ℕ) :=
  (demand B path W X S M).toFinset

variable {B : Board T} {path : Bool} {W : Finset (Window T)} {X S M : ℕ}

theorem mem_target {a : Asset} :
    a ∈ target B path W X S M ↔
      a ∈ anchors B path W ∨ (∃ x ∈ B.labelsLeft X S M, Asset.label x = a) ∨
      ∃ d ∈ B.feesLeft S M, Asset.length d = a := by
  simp [target,demand,headList,anchors]

theorem bit_demand (B : Board T) (path : Bool) (W : Finset (Window T)) (X S M : ℕ) :
    bitSum path (demand B path W X S M) =
      (∑ w ∈ W, ends path B.p w) +
      (if path then 0 else ∑ x ∈ B.labelsLeft X S M, x) +
      ∑ d ∈ B.feesLeft S M, d := by
  cases path <;> simp [bitSum,demand,headList,List.map_map,Function.comp_def,sum_map_toList,
    Window.anchor,Asset.bit,ends,add_assoc]

theorem shifted_ends (B : Board T) (path : Bool) (W : Finset (Window T)) (X : ℕ) :
    (∑ w ∈ W, ends path (B.actual X) w) =
      (∑ w ∈ W, ends path B.p w) + W.card * (if path then (2:ℤ)*X else X) := by
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  cases path <;> simp [ends,Board.actual]
  omega

theorem Pending.congruence (a : Pending B path W) (h : B.Sound X S M)
    (size : T.size = M+S+1) (full : B.P ∪ holes path W = univ)
    (par : B.Parity path X S M) : bitSum path (demand B path W X S M)%2 = 0 := by
  rw [bit_demand]
  have account := a.account full (B.actual X)
  rw [shifted_ends] at account
  have lab := h.sum_labels
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,(a.left_sizes h size full).1] at lab
  have fees := h.sum_fees
  have pay := h.incidence_mod
  rw [Board.Parity,Board.score_eq,aim] at par
  cases path <;> simp only [arity,Bool.false_eq_true,if_false,if_true,one_mul,Nat.cast_mul,
    Nat.cast_ofNat] at account lab par ⊢
  · omega
  · rw [← mul_assoc,mul_comm (W.card:ℤ),mul_assoc] at account
    omega

theorem Pending.demand_law (a : Pending B path W) (h : B.Sound X S M)
    (size : T.size = M+S+1) (full : B.P ∪ holes path W = univ)
    (par : B.Parity path X S M) : Law path (demand B path W X S M) := by
  have eq : demand B path W X S M = assets
      (W.toList.map (fun w => (B.p w.a,if path then B.p w.b else B.p w.a)))
      (B.labelsLeft X S M).toList (B.feesLeft S M).toList := by
    rw [assets,List.map_map]
    rfl
  obtain ⟨one,two⟩ := a.left_sizes h size full
  refine ⟨?_,?_,a.congruence h size full par⟩
  · rw [eq,supplied_assets,anchors_assets,List.length_map,length_toList,length_toList,one]
  · rw [eq,fees_assets,anchors_assets,List.length_map,length_toList,length_toList,two]

#print axioms Pending.demand_law

end
end Cut.MixClose
