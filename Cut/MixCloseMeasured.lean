import Cut.MixCloseTally
import Cut.MixWeightCoverage

/-!
The four score totals read on the physical tree. Length scores
count only the selected regular edges, and so give lower bounds
for paid lengths even when the opening paid some of its own.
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

theorem pay_score {V C W A : Type*} (U : C → Finset A) (f : A → MixWeight.Result V W → Prop) :
    pay (score U f) = fun e => ∑ x ∈ U e.1, hit (f x e.2) := by
  funext e
  simp [pay,score,MixMenu.hit,sum_boole]

theorem selected_count (ok : s.sheet.Good s.zero marked l) :
    (counted l P.orderScore:ℝ) = (selected P (Picks.fromList P l).kept).card := by
  rw [← earned_eq,selected,card_image_of_injective _ Subtype.val_injective]
  unfold earned pay MixWeight.Plan.orderScore
  rw [choices_vertices ok]
  congr 2
  ext x
  simp

theorem pending_count (ok : s.sheet.Good s.zero marked l) :
    (counted l P.volumeScore:ℝ) = (Picks.fromList P l).waiting.card := by
  rw [← earned_eq,earned,MixWeight.Plan.volumeScore,pay_score,Picks.waiting,
    card_image_of_injective _ (window_inj P)]
  simpa only [MixWeight.Plan.afterPending,and_true] using choices_pending ok (fun _ => True)

theorem low_count (ok : s.sheet.Good s.zero marked l) (F : Board T) (j : ℕ) :
    let t := Picks.fromList P l
    (counted l (P.parentScore j):ℝ) =
      (firstHeads (t.board F) path t.waiting j).card := by
  let t := Picks.fromList P l
  have eq : firstHeads (t.board F) path t.waiting j =
      (univ.filter (fun w => t.Wait w ∧ (path = false ∧ t.label (P.first w) < j))).image
        (window P) := by
    ext v
    rw [firstHeads,mem_filter,mem_waiting,mem_image]
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hp,edge⟩
      simp only [window,Picks.value] at edge
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw,hp,edge⟩,rfl⟩
    rintro ⟨w,hw,rfl⟩
    obtain ⟨_,yes,hp,edge⟩ := mem_filter.mp hw
    exact ⟨⟨w,yes,rfl⟩,hp,by simpa only [window,Picks.value] using edge⟩
  dsimp only
  rw [← earned_eq,earned,MixWeight.Plan.parentScore,pay_score,eq,
    card_image_of_injective _ (window_inj P)]
  rw [choices_pending ok (fun x => path = false ∧ x < j)]
  congr 2
  ext x
  simp [t]

theorem high_count (ok : s.sheet.Good s.zero marked l)
    (safe : MixMark.Safe path M marked.toList) (model : Model F mobile P M)
    (h : F.Sound X S M) (j : ℕ) :
    let t := Picks.fromList P l
    (counted l (P.highScore j):ℝ) ≤ (firstPaid (t.board F) M j).card := by
  let t := Picks.fromList P l
  have a : t.Valid M s.zero marked := Picks.valid ok safe
  let A := P.s.filter (fun g => t.Paid g ∧ MixWeight.High P.d.H j (g.read t.label))
  have sub : A.image (fun g => g.read t.label) ⊆ firstPaid (t.board F) M j := by
    refine image_subset_iff.mpr fun g hg => ?_
    obtain ⟨_,paid,lo,hi⟩ := mem_filter.mp hg
    rw [a.range] at lo hi
    exact mem_inter.mpr ⟨model.charged h a paid,mem_before.mpr (by omega)⟩
  have inj : Set.InjOn (fun g : MixWeight.Edge ↥mobile => g.read t.label) A := fun _ hg _ hf =>
    a.distinct (mem_filter.mp hg).2.1 (mem_filter.mp hf).2.1
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  dsimp only
  rw [← earned_eq,earned,MixWeight.Plan.highScore,pay_score,choices_paid ok]
  exact Nat.cast_le.mpr le

#print axioms high_count
#print axioms low_count

end
end Cut.MixClose
