import Cut.MixWeightRepairedTuple

/-! A pair of prescribed singleton or difference readings of
repaired representatives. No statuses of the other windows are
specified. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def representatives (s : Finset V) (z : Result V W) :=
  ∀ x ∈ s, P.U.repr z.pending x = x

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def values (F : Result V W → Prop) := (P.repaired.supp.filter F).image Result.label

theorem repaired_cover {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
    (s : Finset V) (F : Result V W → Prop) (ok : ∀ z, F z → P.representatives s z) :
    prob P.repaired F ≤ (Codes.records (P.values F) s).card * (12*c/P.d.H)^s.card := by
  let t := Codes.records (P.values F) s
  apply Event.many P.repaired t (P.spec s) _ (fun f _ => P.repaired_tuple b s f)
  intro z hz h
  have m : Codes.project s z.label ∈ t := by
    simp only [t,Codes.records,values,mem_image,mem_filter]
    exact ⟨z.label,⟨z,⟨hz,h⟩,rfl⟩,rfl⟩
  exact ⟨_,m,fun x hx => ⟨ok _ h _ hx,(if_pos hx).symm⟩⟩

theorem repaired_pins {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
    (p q : Pin V) (ne : p.scope ≠ q.scope) :
    prob P.repaired (fun z =>
      P.representatives (p.scope ∪ q.scope) z ∧ p.Holds z.label ∧ q.Holds z.label) ≤
      36*(12*c)^4/(P.d.H : ℝ)^2 := by
  let F (z : Result V W) :=
    P.representatives (p.scope ∪ q.scope) z ∧ p.Holds z.label ∧ q.Holds z.label
  apply (P.repaired_cover b _ F (fun _ hz => hz.1)).trans
  have pos : 1 ≤ 12*c := by linarith [b.pos]
  have h := Pin.sizes ne
  apply le_trans _ (pair_scale pos P.K.short h.1 h.2)
  have cond (f : V → ℤ) (hf : f ∈ P.values F) :
      p.Holds f ∧ q.Holds f ∧ ∀ x ∈ p.scope ∪ q.scope, f x ∈ P.d.range := by
    simp only [values,mem_image,mem_filter] at hf
    obtain ⟨z,⟨hs,a,hp,hq⟩,rfl⟩ := hf
    refine ⟨hp,hq,?_⟩
    intro x hx
    have l := P.U.repr_live z.pending x
    rw [a x hx] at l
    have v := mem_ranks.mp ((P.repaired_legal hs).vertex _ l).1
    have r := P.d.r
    rw [Draw.range,mem_Ico]
    omega
  have t := Pin.count_pair p q (P.values F) _ P.d.range subset_union_left subset_union_right ne
    (fun f hf => (cond f hf).1) (fun f hf => (cond f hf).2.1)
    (fun f hf => (cond f hf).2.2)
  have g : 0 < c := by linarith [b.pos]
  have := P.d.h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast t

#print axioms repaired_pins
end Plan

end Cut.MixWeight
