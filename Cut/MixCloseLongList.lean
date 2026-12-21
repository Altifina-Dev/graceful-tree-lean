import Cut.MixCloseLists

/-!
For deficit j use a low label x and a high label y=x+M-j. In a
leaf x is the anchor. In a path the anchor has been chosen and the
two outside lengths can agree for at most one x.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

abbrev LongCase := ℕ × ℤ × ℤ

def limit (M : ℕ) := M - 4*M/5

def longCases (path : Bool) (M : ℕ) :=
  (Ico 20 (limit M)) ×ˢ
    (if path then possibleEnds M ×ˢ possibleEnds M else ({(0,0)} : Finset (ℤ × ℤ)))

def far (M j : ℕ) (x : ℤ) := x + M - j

def longList (path : Bool) (M : ℕ) (i : LongCase) :=
  let j := i.1
  (Icc ((2*(j:ℤ)+4)/5) (3*(j:ℤ)/5)).filter
    (fun x => path = true → i.2.1-x ≠ far M j x-i.2.2)

def longAsk (path : Bool) (M : ℕ) (i : LongCase) (x : ℤ) : Finset Asset :=
  let y := far M i.1 x
  if path then {.label x,.label y,.length (i.2.1-x),.length (y-i.2.2)}
  else {.anchor x x,.label y}

variable {M j : ℕ} {a b x : ℤ} {path : Bool} {i : LongCase}

theorem mem_longCases :
    i ∈ longCases path M ↔ 20 ≤ i.1 ∧ i.1 < limit M ∧
    (if path then (Asset.anchor i.2.1 i.2.2).Allowed true M else i.2 = (0,0)) := by
  rw [longCases,mem_product,mem_Ico,and_assoc]
  split
  · simp [possibleEnds,Asset.Allowed]
    omega
  rw [mem_singleton]

theorem longCases_size (path : Bool) (h : 1 ≤ M) :
    (longCases path M).card ≤ (2*M)^3 := by
  have ends : (possibleEnds M).card ≤ 2*M := by
    refine le_trans (card_filter_le _ _) ?_
    rw [Int.card_Icc]
    omega
  have bound : (if path then possibleEnds M ×ˢ possibleEnds M else
      ({(0,0)} : Finset (ℤ × ℤ))).card ≤ (2*M)*(2*M) := by
    split
    · exact (card_product _ _).trans_le (Nat.mul_le_mul ends ends)
    rw [card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have size : (Ico 20 (limit M)).card ≤ 2*M := by rw [Nat.card_Ico,limit]; omega
  rw [longCases,card_product]
  exact (Nat.mul_le_mul size bound).trans_eq (by ring)

theorem mem_longList : x ∈ longList path M i ↔
    2*(i.1:ℤ) ≤ 5*x ∧ 5*x ≤ 3*(i.1:ℤ) ∧
    (path = true → i.2.1-x ≠ far M i.1 x-i.2.2) := by
  simp only [longList,mem_filter,mem_Icc]
  rw [and_assoc]
  exact and_congr (by omega) (and_congr (by omega) Iff.rfl)

theorem longList_size (m : i ∈ longCases path M) :
    i.1 ≤ 10*(longList path M i).card := by
  let j := i.1
  let U := Icc ((2*(j:ℤ)+4)/5) (3*(j:ℤ)/5)
  let t := (i.2.1+i.2.2+j-M)/2
  have sub : U.erase t ⊆ longList path M i := by
    intro x hx
    obtain ⟨ne,inU⟩ := mem_erase.mp hx
    refine mem_filter.mpr ⟨inU,fun _ e => ?_⟩
    unfold far at e
    unfold t j at ne
    omega
  have low := (mem_longCases.mp m).1
  have := card_le_card sub
  have size : U.card ≤ (U.erase t).card+1 := by
    by_cases h : t ∈ U
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]
    omega
  have k := size.trans (Nat.add_le_add_right this _)
  rw [show U = Icc ((2*(i.1:ℤ)+4)/5) (3*(i.1:ℤ)/5) by rfl,Int.card_Icc] at k
  omega

structure EndsBound (M j : ℕ) (x : ℤ) : Prop where
  low : 1 ≤ x
  strip : x < j
  high : (M:ℤ)-j < far M j x
  cap : far M j x ≤ M
  small : 5*x < 2*(M:ℤ)
  large : 3*(M:ℤ) < 5*far M j x
  long : 4*(M:ℤ) < 5*((M:ℤ)-j)

theorem ends_bound (m : i ∈ longCases path M) (h : x ∈ longList path M i) :
    EndsBound M i.1 x := by
  obtain ⟨j,hi,_⟩ := mem_longCases.mp m
  obtain ⟨lo,cap,_⟩ := mem_longList.mp h
  unfold limit at hi
  constructor <;> (try unfold far) <;> omega

#print axioms longList_size
#print axioms ends_bound

end
end Cut.MixClose
