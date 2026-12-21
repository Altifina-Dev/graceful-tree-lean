import Cut.SliceBranch
import Cut.SliceSeeds

/-!
A piece has a representative in that same piece. Consequently
disjoint pieces of a partition can be labeled independently.
-/

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V : Type*}

noncomputable def batch (F : Finset V) (f : V → V) (z : V) :=
  F.filter (fun v => f v = z)

structure Blocks (R : Rooting V) (F : Finset V) (L : ℕ) (f : V → V) : Prop where
  inside : ∀ v ∈ F, f v ∈ F
  size : ∀ z, (batch F f z).card ≤ L
  same : ∀ v ∈ F, R.parent v ∈ F → f (R.parent v) = f v

variable {R : Rooting V} {H F : Finset V} {L : ℕ} {f g : V → V}

theorem Blocks.merge (p : Blocks R H L f) (q : Blocks R F L g) (dis : Disjoint H F)
    (apart : ∀ v ∈ F, R.parent v ∉ H) (other : ∀ v ∈ H, R.parent v ∉ F) :
    ∃ h, Blocks R (H ∪ F) L h := by
  let h (x : V) := if x ∈ H then f x else g x
  have a (v) (hv : v ∈ H) : h v = f v := if_pos hv
  have b (v) (hv : v ∈ F) : h v = g v := if_neg (disjoint_right.mp dis hv)
  refine ⟨h,?_,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with u|u
    · rw [a v u]
      exact mem_union_left _ (p.inside _ u)
    rw [b v u]
    exact mem_union_right _ (q.inside _ u)
  · intro z
    by_cases hz : z ∈ H
    · refine le_trans (card_le_card ?_) (p.size z)
      intro v hv
      obtain ⟨u,e⟩ := mem_filter.mp hv
      rcases mem_union.mp u with vH|vF
      · exact mem_filter.mpr ⟨vH,(a v vH).symm.trans e⟩
      rw [b v vF] at e
      exact (disjoint_left.mp dis hz (e ▸ q.inside _ vF)).elim
    refine le_trans (card_le_card ?_) (q.size z)
    intro v hv
    obtain ⟨u,e⟩ := mem_filter.mp hv
    rcases mem_union.mp u with vH|vF
    · rw [a v vH] at e
      exact (hz (e ▸ p.inside v vH)).elim
    exact mem_filter.mpr ⟨vF,(b v vF).symm.trans e⟩
  intro v hv hw
  rcases mem_union.mp hv with u|u
  · have m := (mem_union.mp hw).resolve_right (other v u)
    rw [a v u,a _ m,p.same v u m]
  have m := (mem_union.mp hw).resolve_left (apart v u)
  rw [b v u,b _ m,q.same v u m]

theorem trivial_blocks (R : Rooting V) (few : F.card ≤ L) :
    ∃ h, Blocks R F L h := by
  by_cases a : F.Nonempty
  · obtain ⟨v,hv⟩ := a
    exact ⟨fun _ => v,fun _ _ => hv,fun _ =>
      (card_le_card (filter_subset _ _)).trans few,fun _ _ _ => rfl⟩
  exact ⟨id,fun _ h => h,fun _ => (card_le_card (filter_subset _ _)).trans few,
    fun x hx => (a ⟨x,hx⟩).elim⟩

end Cut.Slice
