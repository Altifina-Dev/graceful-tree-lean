import Cut.ManyRead
import Cut.ManyExtend
import Mathlib.Data.Fintype.BigOperators

/-! Independent low digit choices, one per ordinary high row. The
first coordinates used within a block are fixed, so the resulting
admissible function identifies every choice. -/

namespace Cut.Many
open Finset Tiles Exchange
noncomputable section

def Count (m : ℕ) (x : ℝ) :=
  ∃ W : Finset (ℕ → ℕ), W.Nonempty ∧ (∀ w ∈ W, Admissible (size m) m w) ∧
    (∀ f ∈ W, ∀ g ∈ W, (∀ i < size m, f i = g i) → f = g) ∧ x ≤ Real.log W.card

variable {b h m r : ℕ} {R S : List Row} {B : Finset (List Row)} {a : ℝ}

theorem count_choices (grid : Grid b h R S) (family : Family r a B)
    (close : ∀ f : Row → List Row, (∀ t ∈ S, f t ∈ B) →
      ∃ Q, Full m Q ∧ fill r S f ⊆ Q) :
    Count m (S.length * Real.log B.card) := by
  classical
  let A := S.toFinset
  let I := ↥A → ↥B
  let pick (u : I) (t : Row) := if ht : t ∈ A then (u ⟨t,ht⟩).val else []
  have ok (u : I) (t : Row) (ht : t ∈ S) : pick u t ∈ B := by
    rw [show pick u t = _ from dif_pos (show t ∈ A from List.mem_toFinset.mpr ht)]
    exact Subtype.property _
  have choose (u : I) : ∃ w, Admissible (size m) m w ∧ Retains m w (fill r S (pick u)) := by
    obtain ⟨Q,full,keep⟩ := close _ (ok u)
    exact extract full keep
  choose w hw using choose
  have unique (u v : I) (agree : ∀ i < size m, w u i = w v i) : u = v := by
    have same := retained (hw u).2 (hw v).2 agree
    funext t
    have mem : t.val ∈ S := List.mem_toFinset.mp t.property
    have eq := family.unique _ (ok u _ mem) _ (ok v _ mem) (fill_agree same mem)
    simp only [pick,dif_pos t.property] at eq
    exact Subtype.ext eq
  have inj : Function.Injective w := fun u v eq => unique u v (fun _ _ => by rw [eq])
  let W := univ.image w
  have nd : S.Nodup := by
    have e := grid.good.1 0
    rw [List.map_append] at e
    exact List.Nodup.of_map _ (List.nodup_append.mp e).2.1
  have count : W.card = B.card ^ S.length := by
    unfold W
    rw [card_image_of_injective _ inj,card_univ]
    unfold I A
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,List.toFinset_card_of_nodup nd]
  refine ⟨W,?_,?_,?_,?_⟩
  · rw [← card_pos,count]
    exact pow_pos (card_pos.mpr family.nonempty) _
  · intro f hf
    obtain ⟨u,_,rfl⟩ := mem_image.mp hf
    exact (hw u).1
  · intro f hf g hg e
    obtain ⟨u,_,rfl⟩ := mem_image.mp hf
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    exact congrArg w (unique u v e)
  rw [count,Nat.cast_pow,Real.log_pow]

theorem Count.lower {x y : ℝ} (g : Count m x) (le : y ≤ x) : Count m y := by
  obtain ⟨W,n,u,v,c⟩ := g
  exact ⟨W,n,u,v,le.trans c⟩

#print axioms count_choices
end
end Cut.Many
