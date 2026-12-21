import Cut.MixWeightJointBound
import Cut.MixMenuOffers
import Mathlib.Data.Finset.Sigma

/-! Numerical indices of a specification. A complete window has
one index per specified position. Both ends of a pending path
are functions of one index. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {V W : Type*} {path : Bool}

namespace Request

def dom : Request path → Finset (Option (Pos path))
  | .complete s _ => s.image some
  | .anchor _ => {none}

def set (u : Option (Pos path) → ℤ) : Request path → Request path
  | .complete s _ => .complete s (fun i => u (some i))
  | .anchor _ => .anchor (u none)

def active (q : Request path) (o : Outcome path) : Prop :=
  match q, o with
  | .complete _ _, .inl _ => True
  | .anchor _, .inr _ => True
  | _, _ => False

def read : Outcome path → Option (Pos path) → ℤ
  | .inl z, some i => z i
  | .inr a, none => a
  | _, _ => 0

theorem dom_size (q : Request path) : q.dom.card = q.size := by
  cases q with
  | anchor a => exact card_singleton _
  | complete s v => exact card_image_of_injective _ (Option.some_injective _)

theorem set_size (u : Option (Pos path) → ℤ) (q : Request path) : (set u q).size = q.size := by
  cases q <;> rfl

theorem realizes (q : Request path) (o : Outcome path) (u : Option (Pos path) → ℤ)
    (a : q.active o) (m : ∀ i ∈ q.dom, read o i = u i) :
    (set u q).test o = 1 := by
  cases q <;> cases o <;> simp only [active] at a
  · exact prod_eq_one fun i hi => if_pos (m _ (mem_image_of_mem some hi))
  exact if_pos (m _ (mem_singleton_self _))

end Request

abbrev Index (V W : Type*) (path : Bool) := V ⊕ (Σ _ : W, Option (Pos path))

def Proposal.read (z : Proposal V W path) : Index V W path → ℤ
  | .inl x => z.outer x
  | .inr ⟨w,i⟩ => Request.read (z.windows w) i

namespace Pattern
variable (P : Pattern V W path)

def dom : Finset (Index V W path) := P.fixed.disjSum (P.used.sigma (fun w => (P.requests w).dom))

def active (z : Proposal V W path) :=
  ∀ w ∈ P.used, (P.requests w).active (z.windows w)

def set (u : Index V W path → ℤ) : Pattern V W path where
  fixed := P.fixed
  used := P.used
  labels x := u (.inl x)
  requests w := Request.set (fun i => u (.inr ⟨w,i⟩)) (P.requests w)

theorem dom_size : P.dom.card = P.size := by
  simp only [dom,card_disjSum,card_sigma,Request.dom_size,size]

theorem set_size (u : Index V W path → ℤ) : (P.set u).size = P.size := by
  simp only [size,set,Request.set_size]

theorem set_good (h : P.Good) (u : Index V W path → ℤ) : (P.set u).Good := by
  simpa only [Good,set,Request.set_size] using h

theorem realizes (z : Proposal V W path) (u : Index V W path → ℤ)
    (a : P.active z) (m : ∀ i ∈ P.dom, z.read i = u i) :
    (P.set u).test z = 1 := by
  rw [test,prod_eq_one,prod_eq_one,one_mul]
  · intro w hw
    exact Request.realizes _ _ _ (a w hw) (fun i hi =>
      m (.inr ⟨w,i⟩) (inr_mem_disjSum.mpr (mem_sigma.mpr ⟨hw,hi⟩)))
  intro x hx
  exact if_pos (m _ (inl_mem_disjSum.mpr hx))

#print axioms realizes
end Pattern

end Cut.MixWeight
