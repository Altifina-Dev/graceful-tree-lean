import Cut.MixRepairSystem

/-!
All ordinary displacements and all initial single entries occur as
tags. For initial lengths use their positive values in the column
whose two remaining potentials can be taken near the midpoint.
-/

namespace Cut.MixRepair
open Rotation List

def single (path : Bool) (M : ℤ) : Asset → Port
  | .anchor a _ => atAnchor M a
  | .label x => if path then atX M x else atLeaf M x
  | .length d => Signed M (midpoint path) d

def Initial (path : Bool) : Asset → Prop
  | .anchor _ _ => path = false
  | _ => True

variable {path : Bool} {M x : ℤ} {z : Port} {e : Edge} {a : Asset}

theorem gap_neg (h : 10000 ≤ M) : gap M < 0 := by
  unfold gap centerA centerB
  omega

theorem Good.allowed (h : 10000 ≤ M) (g : Good path M z) :
    (actual path M z).Allowed path M := by
  obtain ⟨e,x⟩ := z
  have sm : 100*|x| ≤ 49*M := g.2.1
  by_cases fee : e ∈ lengths path
  · have nz : signedCenter M e+x ≠ 0 := (g.2.2.2 fee).1
    have := center_bound h e
    change (decode path M e x).Allowed path M
    rw [length_decode fee]
    simp only [Asset.Allowed,abs_eq_max_neg] at sm this ⊢
    omega
  have edge := g.1
  have close := g.2.2.1
  cases path <;> simp [edges,three,six,lengths,first,middle,last] at edge fee <;>
    rcases edge with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [actual,decode,Asset.Allowed,anchorEdge,centerA,centerX,centerY,centerB,
        abs_eq_max_neg] at close sm ⊢ <;> first | tauto | omega

theorem Good.eligible (h : 10000 ≤ M) (g : Good path M z) :
    eligible path M z := by
  refine ⟨g.1,?_,g.2.2.1,g.allowed h,fun he => (g.2.2.2 he).2⟩
  have := g.2.1
  split <;> omega

theorem Good.tag (h : 10000 ≤ M) (g : Good path M z) : z ∈ tags path M :=
  mem_tags.mpr (g.eligible h)

theorem actual_single (allow : a.Allowed path M) (one : Initial path a) :
    actual path M (single path M a) = a := by
  cases a with
  | anchor a b =>
    change path = false at one
    subst path
    have p : a = b := allow.1
    subst b
    simp [single,atAnchor,actual,anchorEdge,decode]
  | label x =>
    cases path <;> simp [single,atX,atLeaf,actual,xEdge,leafEdge,decode]
  | length d =>
    have he : midpoint path ∈ lengths path := by cases path <;> decide
    rw [single,actual_signed he,abs_of_pos (by have p : 1 ≤ d := allow.1; omega)]

theorem tag_single (h : 10000 ≤ M) (allow : a.Allowed path M) (one : Initial path a) :
    single path M a ∈ tags path M := by
  apply mem_tags.mpr
  rw [eligible,actual_single allow one]
  refine ⟨?_,?_,?_,allow,?_⟩
  · cases path <;> cases a <;> simp [single,midpoint,atLeaf,atX,atAnchor,Signed,
      anchorEdge,leafEdge,xEdge,first,middle,edges,three,six]
  · cases path <;> cases a <;>
      simp [Asset.Allowed,single,midpoint,atLeaf,atX,atAnchor,Signed,signedCenter,anchorEdge,
        leafEdge,xEdge,first,middle,centerA,centerX,centerY,abs_eq_max_neg] at allow ⊢ <;>
          omega
  · cases path <;> cases a <;>
      simp [Initial,single,atX,atAnchor,Signed,midpoint,xEdge,middle,anchorEdge] at one ⊢
  · intro he hp
    subst path
    cases a with
    | anchor a b => contradiction
    | label x => simp [single,atX,xEdge,lengths,first,middle,last] at he
    | length d =>
      have := gap_neg h
      have pos : 1 ≤ d := allow.1
      simp only [single,Signed,add_sub_cancel]
      omega

#print axioms Good.tag
#print axioms tag_single

end Cut.MixRepair
