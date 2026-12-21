import Cut.MixCloseLayers

/-!
From a selected board and its successful list counts to a
graceful labeling. All budgets here concern the selected board,
before any repayment, parity choice or editing of the reserve.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
  {path : Bool} {W : Finset (Window T)} {X S M Δ d r e b : ℕ} {marked : Finset Asset}
  {L U V : Finset T.V}

theorem close (h : B.Sound X S M) (p : Pending B path W) (q : Plan B path W X S Δ d A L U V)
    (o : Opening B M S A z marked) (res : Reserve path M b marked)
    (size : T.size = M+S+1) (narrow : 10*S ≤ M) (lo : 20 ≤ r) (cut : r ≤ S/10) (small : 3 ≤ d)
    (marks : anchors B path W ⊆ marked) (enough : path = true → missed B M (limit M) < W.card)
    (starts : StartLists B M r A z marked) (long : LongLists B path W M r marked)
    (layers : L.Nonempty → MiddleLists M Δ (layerCap B M Δ L marked) marked)
    (many : MiddleLists M d (finalCap B M Δ d L U marked) marked)
    (short : (heads marked).card ≤ W.card + e)
    (total : width path * W.card ≤ marked.card + e)
    (room : 3*(e + missed B M (limit M)) + 2*finalCap B M Δ d L U marked ≤ b) :
    Graceful T.G := by
  have stop : r ≤ limit M := by unfold limit; omega
  obtain ⟨C,c,a⟩ := start h o narrow cut stop starts q.away
  obtain ⟨D,F,g,t⟩ := long_run h p c a q.off_holes lo stop res.legal marks long enough
  obtain ⟨Z,ok,ext,left,full,pay,par,cost⟩ := q.middle p t g (by omega) narrow small layers many
  have sub := (p.anchors_sub ext t.sub).trans marks
  refine left.finish (e := e + missed B M (limit M)) ok size full pay par res sub ?_ ?_ ?_
  · have := t.lost
    omega
  · have := (Nat.mul_le_mul_left (width path) (card_le_card t.sub)).trans total
    omega
  · omega

#print axioms close

end
end Cut.MixClose
