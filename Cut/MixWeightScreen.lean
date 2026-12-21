import Cut.MixWeightJointObjects

/-! Drop rows with repeated labels or repeated lengths within
one component. Each comparison is bounded by summing joint
weights over the H possible numbers. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def block (i : C) := univ.filter (fun x => P.L.comp x = i)
def arcs (i : C) := P.s.filter (fun g => P.L.comp g.left = i)
def windows (i : C) := univ.filter (fun w => P.L.comp (P.first w) = i)

theorem mem_block {i : C} {x : V} : x ∈ P.block i ↔ P.L.comp x = i :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mem_arcs {i : C} {g : Edge V} : g ∈ P.arcs i ↔ g ∈ P.s ∧ P.L.comp g.left = i :=
  mem_filter

theorem mem_windows {i : C} {w : W} : w ∈ P.windows i ↔ P.L.comp (P.first w) = i :=
  mem_filter.trans (and_iff_right (mem_univ _))

def clashVertex (z : Result V W) (p : V × V) :=
  p.1 ≠ p.2 ∧ P.U.Live z.pending p.1 ∧ P.U.Live z.pending p.2 ∧
    z.label p.1 = z.label p.2

def clashEdge (z : Result V W) (p : Edge V × Edge V) :=
  p.1 ≠ p.2 ∧ P.U.Paid z.pending p.1 ∧ P.U.Paid z.pending p.2 ∧
    p.1.read z.label = p.2.read z.label

def Screen (i : C) (z : Result V W) :=
  (∀ p ∈ P.block i ×ˢ P.block i, ¬ P.clashVertex z p) ∧
  ∀ p ∈ P.arcs i ×ˢ P.arcs i, ¬ P.clashEdge z p

def screenCost (c : ℝ) (i : C) :=
  (((P.block i).card : ℝ)^2 + ((P.arcs i).card : ℝ)^2) * (P.d.H*P.jointCost c)

theorem joint_nonneg (c : ℝ) : 0 ≤ P.jointCost c := by unfold jointCost; positivity

theorem screen_nonneg (c : ℝ) (i : C) : 0 ≤ P.screenCost c i := by
  have := P.d.h
  have := P.joint_nonneg c
  unfold screenCost
  positivity

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
variable {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
include b

theorem vertex_collision (x y : V) :
    prob P.repaired (fun z => P.clashVertex z (x,y)) ≤ P.d.H*P.jointCost c := by
  by_cases n : x = y
  · have := P.d.h
    have := P.joint_nonneg c
    simp [clashVertex,n,prob]
    positivity
  rw [← rank_card P.d.h.le]
  apply Event.many P.repaired (ranks P.d.H)
    (fun j z => P.vertexEvent x j z ∧ P.vertexEvent y j z) _
    (fun j _ => P.equal_labels b n j)
  intro z hz h
  obtain ⟨_,m,t,e⟩ := h
  exact ⟨z.label x,((P.repaired_legal hz).vertex _ m).1,⟨m,rfl⟩,t,e.symm⟩

theorem edge_collision {g f : Edge V} (a : g ∈ P.s) (m : f ∈ P.s) :
    prob P.repaired (fun z => P.clashEdge z (g,f)) ≤ P.d.H*P.jointCost c := by
  by_cases n : g = f
  · have := P.d.h
    have := P.joint_nonneg c
    simp [clashEdge,n,prob]
    positivity
  rw [← rank_card P.d.h.le]
  apply Event.many P.repaired (ranks P.d.H)
    (fun j z => P.edgeEvent g j z ∧ P.edgeEvent f j z) _
    (fun j _ => P.joint_edges b a m n j j)
  intro z hz h
  obtain ⟨_,t,u,e⟩ := h
  obtain ⟨lo,hi,_⟩ := (P.repaired_legal hz).length _ a t
  exact ⟨g.read z.label,mem_ranks.mpr ⟨lo.le,hi⟩,⟨t,rfl⟩,u,e.symm⟩

theorem screen_weight (i : C) :
    prob P.repaired (fun z => ¬ P.Screen i z) ≤ P.screenCost c i := by
  let v (z : Result V W) := ∃ p ∈ P.block i ×ˢ P.block i, P.clashVertex z p
  let e (z : Result V W) := ∃ p ∈ P.arcs i ×ˢ P.arcs i, P.clashEdge z p
  have t := Event.many P.repaired (P.block i ×ˢ P.block i)
    (fun p z => P.clashVertex z p) (F := v) (fun _ _ h => h)
    (fun p _ => P.vertex_collision b p.1 p.2)
  have u := Event.many P.repaired (P.arcs i ×ˢ P.arcs i)
    (fun p z => P.clashEdge z p) (F := e) (fun _ _ h => h)
    (fun p hp => P.edge_collision b (P.mem_arcs.mp (mem_product.mp hp).1).1
      (P.mem_arcs.mp (mem_product.mp hp).2).1)
  have x := add_le_add t u
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← sq,← sq,← add_mul] at x
  apply le_trans _ x
  apply Event.cover
  intro z _ h
  by_contra n
  exact h ⟨fun p hp m => n (Or.inl ⟨p,hp,m⟩),
    fun p hp m => n (Or.inr ⟨p,hp,m⟩)⟩

#print axioms screen_weight
end Plan

end Cut.MixWeight
