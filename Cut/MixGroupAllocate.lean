import Cut.MixGroupGrid
import Cut.MixMarkCapacity

/-!
Only the capacity of a site has to be budgeted. Once it is
sufficient, each pair automatically receives exactly its own
demand and the individual tests retain the right capacities.
-/

namespace Cut.MixSelect.Grid
open MixMark MixMenu Pick Finset
open scoped Classical
noncomputable section

variable {V G S I A R : Type*} {M W : ℕ} [Fintype I] [DecidableEq I]
    [DecidableEq V] [Fintype G] [Fintype S] (p : Grid V G S M W)
    (P : Rows (V ⊕ G) R) (u : Menu V I A) (q : Offer S)

def avail (g : G) := prob (menus u.laws) (fun x => ∀ v ∈ p.group g, u.ready v x)

omit [Fintype G] [Fintype S] in
theorem avail_le (g : G) :
    u.chance (p.label g) + u.chance (p.fee g) - 1 ≤ p.avail u g := by
  refine (simultaneous _ _ _).trans (prob_mono _ ?_)
  intro x h v m
  rcases mem_insert.mp m with rfl|e
  · exact h.1
  rw [mem_singleton.mp e]
  exact h.2

def Fits := ∀ g, P.demand (.inr g) ≤ p.avail u g * q.weight (p.site g)

def allocate (ok : p.Fits P u q) : Bundle I A G V p.Block S where
  old := u.laws
  accept := u.ready
  uses := u.test
  depends := u.uses
  groups := p.group
  extra := {
    site := p.site
    block := p.block
    capacity := q
    base := p.avail u
    demand := fun g => P.demand (.inr g)
    pos := fun _ => (prob_bounds _ _).1
    lo := fun _ => sum_nonneg fun _ m => P.pos _ (mem_filter.mp m).1
    fits := ok }
  base := fun _ => rfl
  same := fun _ _ _ h m => Subtype.ext ((p.index_eq h).trans (p.index_eq m).symm)
  distinct := fun _ _ _ h m => p.single h m

theorem decoded (ok : p.Fits P u q) (e : R) :
    physical (p.allocate P u q ok) P e = P.covered p.group e := by
  have eq : (p.allocate P u q ok).own = Rows.entries p.group := by
    funext a
    cases a <;> rfl
  unfold physical Rows.covered
  rw [eq]
  ext v
  simp only [mem_biUnion]

omit [Fintype G] in
theorem scaled {a : S → ℝ} {β γ τ : ℝ} (pos : ∀ s, 0 ≤ a s)
    (sum : (∑ s, a s)*β ≤ 1) (bp : 0 ≤ β) (slack : γ ≤ (1-2*τ)*β)
    (lab : ∀ g, 1-τ ≤ u.chance (p.label g)) (fee : ∀ g, 1-τ ≤ u.chance (p.fee g))
    (lim : ∀ g, P.demand (.inr g) ≤ γ*a (p.site g)) :
    ∃ cost : Offer S, p.Fits P u cost := by
  let cost : Offer S :=
    ⟨fun s => a s * β,fun s => mul_nonneg (pos s) bp,by rwa [← sum_mul]⟩
  refine ⟨cost,fun g => (lim g).trans ?_⟩
  have b : 1-2*τ ≤ p.avail u g := by linarith [p.avail_le u g,lab g,fee g]
  have h := mul_le_mul_of_nonneg_right
    (slack.trans (mul_le_mul_of_nonneg_right b bp)) (pos (p.site g))
  exact h.trans_eq (by unfold cost; dsimp; ring)

#print axioms scaled
#print axioms decoded

end
end Cut.MixSelect.Grid
