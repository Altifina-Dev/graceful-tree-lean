import Cut.MixRepairLaw

/-!
After the first round, both ends of a path anchor have the fixed
gap. A supplied label can go to either internal column and a fee
can go, with positive sign, to any length column.
-/

namespace Cut.MixRepair
open Rotation List

def atAnchor (M a : ℤ) : Port := (anchorEdge,a-centerA M)
def atLeaf (M x : ℤ) : Port := (leafEdge,centerX M-x)
def atX (M x : ℤ) : Port := (xEdge,x-centerX M)
def atY (M x : ℤ) : Port := (yEdge,x-centerY M)

def Movable (path : Bool) (M : ℤ) : Asset → Prop
  | .anchor a b => Good path M (atAnchor M a) ∧ b = (if path then a+gap M else a)
  | .label x => if path then Good true M (atX M x) ∧ Good true M (atY M x)
                else Good false M (atLeaf M x)
  | .length d => 0 < d ∧ ∀ e ∈ lengths path, Good path M (Signed M e d)

variable {path : Bool} {M K : ℤ} {z : Port} {e : Edge}

theorem narrow_fee (h : 10000 ≤ M) (he : e ∈ lengths path) {x : ℤ}
    (good : Good path M (e,x)) (small : 1000*|x| ≤ 475*M) :
    Movable path M (actual path M (e,x)) := by
  have nz := (good.2.2.2 he).1
  have pos := abs_pos.mpr nz
  have bound : 1000*|signedCenter M e| ≤ 5*M := by
    unfold signedCenter centerX centerY centerB centerA
    rw [abs_eq_max_neg]
    split <;> try split <;> omega
    omega
  have tiny : 100*|signedCenter M e+x| ≤ 48*M := by
    simp only [abs_eq_max_neg] at small bound ⊢
    omega
  change Movable path M (decode path M e x)
  rw [length_decode he]
  refine ⟨pos,fun d hd => Good.of_signed h hd (ne_of_gt pos) (fun _ => ?_) ?_⟩
  · have neg : gap M < 0 := by unfold gap centerA centerB; omega
    exact ne_of_gt (neg.trans pos)
  · rwa [abs_abs]

theorem narrow_label (h : 10000 ≤ M) {x : ℤ}
    (a : 1000*|x-centerX M| ≤ 475*M ∨ 1000*|x-centerY M| ≤ 475*M) :
    Movable true M (.label x) := by
  simp [Movable,Good,atX,atY,edges,six,lengths,xEdge,yEdge,anchorEdge,first,middle,last]
  simp only [centerX,centerY,abs_eq_max_neg] at a ⊢
  omega

theorem ready_narrow (h : 10000 ≤ M) (good : Good path M z)
    (small : 1000*|z.2| ≤ 475*M) : Movable path M (actual path M z) := by
  obtain ⟨e,x⟩ := z
  change 1000*|x| ≤ _ at small
  by_cases anc : e = anchorEdge
  · subst e
    change Good path M (atAnchor M (centerA M+x)) ∧
      (if path then centerB M else centerA M)+x =
        (if path then centerA M+x+gap M else centerA M+x)
    exact ⟨by simpa [atAnchor] using good,by cases path <;> simp [gap]; omega⟩
  by_cases fee : e ∈ lengths path
  · exact narrow_fee h fee good small
  have edge := good.1
  change e ∈ edges path at edge
  cases path
  · have : e = leafEdge := by
      change e ∈ [anchorEdge,first,leafEdge] at edge
      change e ∉ [first] at fee
      simp only [mem_cons,not_mem_nil,or_false] at edge fee
      tauto
    subst e
    change Good false M (atLeaf M (centerX M-x))
    simpa [atLeaf] using good
  · change e ∈ [anchorEdge,xEdge,yEdge,first,middle,last] at edge
    change e ∉ [first,middle,last] at fee
    simp only [mem_cons] at edge
    rcases edge with eq|rfl|rfl|p
    · contradiction
    · exact narrow_label h (.inl (by rw [add_sub_cancel_left]; exact small))
    · exact narrow_label h (.inr (by rw [add_sub_cancel_left]; exact small))
    · exact (fee (by simpa only [mem_cons] using p)).elim

theorem ready_remaining (h : 10000 ≤ M) (tiny : 100*K ≤ M) {f : Pot}
    (o : Suitable path K (Good path M) z f) (size : 100*|z.2| ≤ 49*M)
    {u : Port} (m : u ∈ rest path z f) : Movable path M (actual path M u) := by
  obtain ⟨good,small⟩ := o.2 _ m
  unfold Shrink at small
  exact ready_narrow h good (by omega)

#print axioms ready_remaining

end Cut.MixRepair
