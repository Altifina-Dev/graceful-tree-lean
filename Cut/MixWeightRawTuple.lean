import Cut.MixWeightRepresent

/-! A prescribed tuple of active representatives can be split
according to which of them are pending anchors. At most two
possibilities per coordinate are charged. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open MixMenu (prob)

theorem split_set {I A : Type*} (p : Pick.Law A) (s : Finset I)
    (F : A → Prop) (G : Finset I → A → Prop)
    (h : ∀ a ∈ p.supp, F a → ∃ t ⊆ s, G t a)
    {B : ℝ} (b : ∀ t ⊆ s, prob p (G t) ≤ B^s.card) :
    prob p F ≤ (2*B)^s.card := by
  have t := Event.many p s.powerset G (F := F)
    (fun a ha f => by obtain ⟨t,mt,k⟩ := h a ha f; exact ⟨t,mem_powerset.mpr mt,k⟩)
    (fun t ht => b t (mem_powerset.mp ht))
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow] at t
  exact t

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def rawSpec (s : Finset V) (f : V → ℤ) (z : Proposal V W path) :=
  ∀ x ∈ s, P.U.repr (mode z) x = x ∧ P.U.value P.d.H z x = f x

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem raw_tuple {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
    (s : Finset V) (f : V → ℤ) :
    prob (P.U.proposals P.K) (P.rawSpec s f) ≤ (2*(c/P.d.H))^s.card := by
  let G (t : Finset V) (z : Proposal V W path) :=
    P.rawSpec s f z ∧ ∀ x ∈ s, x ∈ t ↔ P.U.Held (mode z) x
  apply split_set _ _ _ G
  · intro z _ h
    exact ⟨_,filter_subset (P.U.Held (mode z)) s,h,fun x hx =>
      by simp only [mem_filter,hx,true_and]⟩
  intro t _
  let a := P.U.readIndex (fun x => x ∈ t)
  have read (z : Proposal V W path) (h : G t z) (x : V) (hx : x ∈ s) :
      a x = P.U.index (mode z) x := by
    rw [← P.U.readIndex_eq]
    simp only [a,readIndex,h.2 x hx]
  by_cases ex : ∃ z, G t z
  · obtain ⟨z,hz⟩ := ex
    have rev (x : V) (hx : x ∈ s) : P.U.resolve (a x) = x := by
      rw [read z hz x hx]
      exact (hz.1 x hx).1
    have inj : Set.InjOn a s := by
      intro x hx y hy k
      exact (rev x hx).symm.trans ((congrArg P.U.resolve k).trans (rev y hy))
    have bound := P.U.specified P.K b (s.image a) (fun u => f (P.U.resolve u))
    rw [card_image_of_injOn inj] at bound
    apply le_trans _ bound
    apply Event.mono
    intro u _ hu i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [rev x hx,read u hu x hx]
    have v := hu.1 x hx
    refine ⟨P.U.index_active rfl _,?_⟩
    simpa only [P.U.value_read P.d.H (z := u) rfl,P.U.repr_zero _ v.1,add_zero] using v.2
  have h := P.d.h
  have t : 0 < c := by linarith [b.pos]
  apply Pick.Law.avg_le
  intro z _
  rw [MixMenu.hit_false (fun k => ex ⟨z,k⟩)]
  positivity

#print axioms raw_tuple
end Plan

end Cut.MixWeight
