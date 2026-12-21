import Cut.MixWeightTwoEntries

/-! Any simultaneously active set of numerical indices determines
a pattern. An index of a pending window cannot be requested with
an interior position of that same window. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Index
variable {V W : Type*} {path : Bool}

def active (z : Proposal V W path) : Index V W path → Prop
  | .inl _ => True
  | .inr ⟨w,none⟩ => (z.windows w).isRight
  | .inr ⟨w,some _⟩ => (z.windows w).isLeft

variable (s : Finset (Index V W path))

def Compatible := ∀ w, Sum.inr ⟨w,none⟩ ∈ s → ∀ i, Sum.inr ⟨w,some i⟩ ∉ s

theorem compatible {z : Proposal V W path} (a : ∀ i ∈ s, active z i) : Compatible s := by
  intro w h i m
  have b := a _ h
  have c := a _ m
  simp only [active] at b c
  cases e : z.windows w <;> simp [e] at b c

variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

def chosen : Pattern V W path where
  fixed := univ.filter (fun x => Sum.inl x ∈ s)
  labels _ := 0
  used := univ.filter (fun w => ∃ j, Sum.inr ⟨w,j⟩ ∈ s)
  requests w :=
    if Sum.inr ⟨w,none⟩ ∈ s then .anchor 0
    else .complete (univ.filter (fun i => Sum.inr ⟨w,some i⟩ ∈ s)) (fun _ => 0)

theorem chosen_good : (chosen s).Good := by
  intro w hw
  obtain ⟨j,hj⟩ := (mem_filter.mp hw).2
  simp only [chosen]
  split
  · exact Nat.zero_lt_one
  next n =>
    cases j with
    | none => contradiction
    | some i => exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem chosen_dom (h : Compatible s) : (chosen s).dom = s := by
  ext j
  cases j with
  | inl x => simp [Pattern.dom,chosen]
  | inr j =>
    obtain ⟨w,i⟩ := j
    simp only [Pattern.dom,chosen,inr_mem_disjSum,mem_sigma,mem_filter,mem_univ,true_and]
    split
    · next a =>
        cases i with
        | none =>
          simp only [Request.dom,mem_singleton,a,and_true,iff_true]
          exact ⟨none,a⟩
        | some i => simp [Request.dom,h w a i]
    · next a =>
        cases i with
        | none => simp [Request.dom,a]
        | some i =>
          simp only [Request.dom,mem_image,mem_filter,mem_univ,true_and,
            Option.some.injEq,exists_eq_right]
          exact ⟨And.right,fun b => ⟨⟨some i,b⟩,b⟩⟩

theorem chosen_active {z : Proposal V W path} (a : ∀ i ∈ s, active z i) :
    (chosen s).active z := by
  intro w hw
  obtain ⟨j,hj⟩ := (mem_filter.mp hw).2
  simp only [chosen]
  split
  · next h =>
      have b := a _ h
      simp only [active] at b
      cases e : z.windows w <;> simp [e,Request.active] at b ⊢
  · next h =>
      cases j with
      | none => contradiction
      | some i =>
        have b := a _ hj
        simp only [active] at b
        cases e : z.windows w <;> simp [e,Request.active] at b ⊢

#print axioms chosen_dom
#print axioms chosen_active
end Index

end Cut.MixWeight
