import Cut.MixCloseMeasured

/-!
Pass the four score estimates through to the board. Half of the
ordinary error allowance suffices for the unchosen mobile vertices.
The other half remains for vertices omitted before selection.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixPlace (Choice Setting)
open MixMenu (hit)
open MixWeight.Plan (counted earned earned_eq pay score)
open scoped Classical
noncomputable section

variable {T : Tree} {J C W I : Type*} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    [Fintype C] [DecidableEq C] [Fintype I] {path : Bool} {mobile : Finset T.V}
    {M K X S u : ℕ} {P : MixWeight.Plan ↥mobile J C W path} {s : Setting P I M K}
    {l : List (Choice ↥mobile C W)} {marked : Finset Asset} {F : Board T} {δ : ℝ}

omit [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] in
theorem selected_sub (P : MixWeight.Plan ↥mobile J C W path) (Q : Finset C) :
    selected P Q ⊆ mobile := image_subset_iff.mpr (fun x _ => x.property)

theorem reached_size (ok : s.sheet.Good s.zero marked l) (reach : P.Reached M u (δ/2) l) :
    ((mobile \ selected P (Picks.fromList P l).kept).card:ℝ) ≤ δ/2*M := by
  have cmp := reach.order
  rw [Fintype.card_coe,selected_count ok] at cmp
  rw [card_sdiff_of_subset (selected_sub ..),Nat.cast_sub (card_le_card (selected_sub ..))]
  linarith only [cmp]

theorem reached_coverage (ok : s.sheet.Good s.zero marked l) (reach : P.Reached M u (δ/2) l)
    (safe : MixMark.Safe path M marked.toList) (model : Model F mobile P M)
    (h : F.Sound X S M) (pos : 0 < δ) :
    let t := Picks.fromList P l
    Coverage (t.board F) path t.waiting M u P.D δ := by
  dsimp only
  constructor
  · have cmp := reach.volume
    rw [pending_count ok] at cmp
    linarith only [cmp,mul_nonneg pos.le (Nat.cast_nonneg M)]
  · intro j lo hi
    have le := high_count ok safe model h j
    linarith only [reach.high j lo hi,le,mul_nonneg pos.le (Nat.cast_nonneg j)]
  intro j lo hi
  have low := reach.parent j lo hi.le
  rw [low_count ok F] at low
  change MixWeight.Plan.honestMarks P.D (fun x => path = false ∧ x < j) ≤ _
  linarith only [low,mul_nonneg pos.le (Nat.cast_nonneg j)]

#print axioms reached_coverage
#print axioms reached_size

end
end Cut.MixClose
