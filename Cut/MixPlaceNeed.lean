import Cut.MixWeightUnion
import Cut.MixPackDecode

/-!
Translate a repaired realization of one component into its numerical
needs. A pending window consumes one anchor. In the zero-site case
a pending anchor also pays for its contact, so that contact has no
separate length request.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open scoped Classical
noncomputable section

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    (P : Plan V J C W path)

def billed (zero : Bool) (z : Result V W) (g : Edge V) :=
  P.U.Paid z.pending g ∧ ¬ (zero = true ∧ ∃ w, g = P.zeroEdge w ∧ z.pending w = true)

def need (M : ℕ) (zero : Bool) (i : C) (z : Result V W) :=
  ((P.block i).filter (fun x => ¬P.U.Held z.pending x)).image (fun x => Asset.label (z.label x)) ∪
  ((P.arcs i).filter (billed P zero z)).image (fun g => Asset.length (g.read z.label)) ∪
  ((P.windows i).filter (fun w => z.pending w)).image
    (fun w => MixMark.head path M (z.label (P.first w)))

variable {M : ℕ} {zero : Bool} {i : C} {z : Result V W} {j : ℤ}

theorem mem_label :
    Asset.label j ∈ need P M zero i z ↔ ∃ x ∈ P.block i, P.labelEvent x j z := by
  simp [need,MixMark.head,Plan.labelEvent,and_assoc]

theorem mem_fee :
    Asset.length j ∈ need P M zero i z ↔ ∃ g ∈ P.arcs i, P.billEvent zero g j z := by
  simp [need,MixMark.head,Plan.billEvent,Plan.edgeEvent,billed,and_assoc,and_left_comm,and_comm]

theorem mem_anchor :
    MixMark.head path M j ∈ need P M zero i z ↔ ∃ w ∈ P.windows i, P.pendingEvent w j z := by
  cases path <;> simp [need,MixMark.head,Plan.pendingEvent,and_assoc]

theorem need_size :
    (need P M zero i z).card ≤ (P.block i).card + (P.arcs i).card + (P.windows i).card := by
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ?_ ?_)) ?_) <;> exact card_image_le.trans (card_filter_le _ _)

theorem need_legal (size : P.d.H = M+1) (legal : P.Legal z) :
    need P M zero i z ⊆ numbers path M := by
  intro a ha
  apply mem_numbers.mpr
  rcases mem_union.mp ha with m|m
  · rcases mem_union.mp m with t|t
    · obtain ⟨x,h,rfl⟩ := mem_image.mp t
      have b := mem_ranks.mp (legal.vertex x (P.U.not_held_live (mem_filter.mp h).2)).1
      exact ⟨z.label x,b.1,by omega,.inl rfl⟩
    obtain ⟨g,h,rfl⟩ := mem_image.mp t
    obtain ⟨arc,paid⟩ := mem_filter.mp h
    obtain ⟨lo,hi,_⟩ := legal.length g (P.mem_arcs.mp arc).1 paid.1
    exact ⟨g.read z.label,lo.le,by omega,.inr (.inl rfl)⟩
  obtain ⟨w,_,rfl⟩ := mem_image.mp m
  have b := mem_ranks.mp (legal.vertex _ (P.first_live z.pending w)).1
  exact ⟨z.label (P.first w),b.1,by omega,.inr (.inr rfl)⟩

#print axioms need_legal
#print axioms mem_anchor

end
end Cut.MixPlace
