import Cut.MixWeightLabelsByIndex

/-! The numerical representative of a grouped contact may be
taken to be its label. An ungrouped request uses its own label
or length. Each reading is supported on at most two vertices. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open Windows

inductive Reading (V : Type*)
  | vertex (x : V)
  | edge (g : Edge V)

variable {V J C W : Type*} [DecidableEq V] {L : Layout V J C} {path : Bool}

namespace Reading

def source : Reading V → Finset V
  | .vertex x => {x}
  | .edge (.mobile x y) => {x,y}
  | .edge (.contact x _) => {x}

def scope (U : Windows L path W) (σ : W → Bool) (a : Reading V) :=
  a.source.image (U.repr σ)

theorem size (a : Reading V) : a.source.card ≤ 2 := by
  cases a with
  | vertex _ => simp [source]
  | edge g =>
    cases g with
    | contact _ _ => simp [source]
    | mobile _ _ => exact (card_insert_le _ _).trans_eq (by simp)

end Reading

namespace Plan
variable [Fintype V] [Fintype W] (P : Plan V J C W path)

def event (j : ℤ) (z : Result V W) : Reading V → Prop
  | .vertex x => P.vertexEvent x j z
  | .edge g => P.edgeEvent g j z

def existsAt : Reading V → Prop
  | .vertex _ => True
  | .edge g => g ∈ P.s

def pin (σ : W → Bool) (j : ℤ) : Reading V → Pin V
  | .vertex x => .single (P.U.repr σ x) (j-P.U.bias P.d.H σ x)
  | .edge (.contact x a) => .single (P.U.repr σ x) (j+a-P.U.bias P.d.H σ x)
  | .edge (.mobile x y) =>
    if n : P.U.repr σ y ≠ P.U.repr σ x then
      .gap (P.U.repr σ y) (P.U.repr σ x)
        (P.U.bias P.d.H σ y-P.U.bias P.d.H σ x) j n
    else .single (P.U.repr σ x) j

theorem pin_scope (σ : W → Bool) (j : ℤ) (a : Reading V) :
    (P.pin σ j a).scope = a.scope P.U σ := by
  cases a with
  | vertex _ => simp [pin,Pin.scope,Reading.scope,Reading.source]
  | edge g =>
    cases g with
    | contact _ _ => simp [pin,Pin.scope,Reading.scope,Reading.source]
    | mobile x y =>
      simp only [pin,Reading.scope,Reading.source,image_insert,image_singleton]
      split
      · exact pair_comm _ _
      next h =>
        simp only [Pin.scope,not_not.mp h,insert_eq_of_mem (mem_singleton_self _)]

theorem pin_holds {z : Result V W} (g : P.Legal z) {j : ℤ} {a : Reading V}
    (m : P.existsAt a) (v : P.event j z a) :
    (P.pin z.pending j a).Holds z.label := by
  cases a with
  | vertex x =>
    simp only [pin,Pin.Holds]
    exact eq_sub_iff_add_eq.mpr ((P.realize_label g v.1).symm.trans v.2)
  | edge e =>
    cases e with
    | contact x a =>
      simp only [pin,Pin.Holds]
      have h : z.label x-a = j := v.2
      exact eq_sub_iff_add_eq.mpr ((P.realize_label g v.1).symm.trans (sub_eq_iff_eq_add.mp h))
    | mobile x y =>
      have ne := P.distinct_repr (x := y) (y := x) (Or.inr m) v.1.2 v.1.1
      simp only [pin,dif_pos ne,Pin.Holds]
      have h : |z.label y-z.label x| = j := v.2
      rw [← h]
      congr 1
      rw [P.realize_label g v.1.1,P.realize_label g v.1.2]
      ring

theorem pin_agree {σ τ : W → Bool} (j : ℤ) (a : Reading V)
    (m : ∀ x ∈ a.source, P.U.Held σ x ↔ P.U.Held τ x) :
    P.pin σ j a = P.pin τ j a := by
  cases a with
  | vertex x =>
    have b := m x (mem_singleton_self _)
    simp only [pin,P.U.repr_agree b,P.U.bias_agree _ b]
  | edge g =>
    cases g with
    | contact x v =>
      have b := m x (mem_singleton_self _)
      simp only [pin,P.U.repr_agree b,P.U.bias_agree _ b]
    | mobile x y =>
      have b := m x (mem_insert_self _ _)
      have c := m y (mem_insert_of_mem (mem_singleton_self _))
      simp only [pin,P.U.repr_agree b,P.U.bias_agree _ b,P.U.repr_agree c,P.U.bias_agree _ c]

#print axioms pin_holds
#print axioms pin_agree
end Plan

end Cut.MixWeight
