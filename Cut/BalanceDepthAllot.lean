import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
Balance finitely many integer weights at once. Number the blocks of
each fixed weight vector and distribute them cyclically. The rounding
cost per vector in any bin is at most the maximum single weight.
-/

namespace Cut.BalanceDepth
open Finset

variable {C A : Type*} [Fintype A] [DecidableEq A] {M j : ℕ}

private noncomputable def index (s : Finset C) [DecidableEq C] (x : C) : ℕ :=
  if h : x ∈ s then (Fintype.equivFin (↥s) ⟨x,h⟩).val else 0

private theorem index_bound [DecidableEq C] (s : Finset C) {x : C} (m : x ∈ s) :
    index s x < s.card := by
  rw [index,dif_pos m]
  simpa only [Fintype.card_coe] using (Fintype.equivFin (↥s) ⟨x,m⟩).isLt

private theorem index_inj [DecidableEq C] (s : Finset C) {x y : C}
    (m : x ∈ s) (n : y ∈ s) (e : index s x = index s y) : x = y := by
  rw [index,index,dif_pos m,dif_pos n] at e
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext e))

private theorem cyclic [DecidableEq C] (s : Finset C) (b : C → Fin j)
    (e : ∀ x ∈ s, (b x).val = index s x % j) (i : Fin j) :
    j * (s.filter (fun x => b x = i)).card ≤ s.card + j := by
  have sub : (s.filter (fun x => b x = i)).card ≤ (range (s.card / j + 1)).card := by
    apply card_le_card_of_injOn (fun x => index s x / j)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (index_bound _ (mem_filter.mp hx).1).le))
    · intro x hx y hy d
      obtain ⟨m,ex⟩ := mem_filter.mp hx
      obtain ⟨n,ey⟩ := mem_filter.mp hy
      apply index_inj s m n
      change index s x / j = index s y / j at d
      have g := Nat.div_add_mod (index s x) j
      rw [d,← e _ m,ex,← ey,e _ n,Nat.div_add_mod] at g
      exact g.symm
  rw [card_range] at sub
  apply (Nat.mul_le_mul_left j sub).trans
  rw [mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le s.card j) _

def overhead (A : Type*) [Fintype A] [DecidableEq A] (M j : ℕ) :=
  Fintype.card (A → Fin (M+1)) * (j*M)

theorem allot [DecidableEq C] (s : Finset C) (w : C → A → Fin (M+1)) (pos : 0 < j) :
    ∃ b : C → Fin j, ∀ (a : A) (i : Fin j),
      j * (∑ x ∈ s with b x = i, (w x a).val) ≤
      (∑ x ∈ s, (w x a).val) + overhead A M j := by
  let fiber (σ : A → Fin (M+1)) := s.filter (fun x => w x = σ)
  let b (x : C) : Fin j := ⟨index (fiber (w x)) x % j,Nat.mod_lt _ pos⟩
  have per (σ : A → Fin (M+1)) (a : A) (i : Fin j) :
      j * (∑ x ∈ (s.filter (fun x => b x = i)) with w x = σ, (w x a).val) ≤
        (∑ x ∈ fiber σ, (w x a).val) + j*M := by
    have eq (x : C) (m : x ∈ fiber σ) : (b x).val = index (fiber σ) x % j := by
      change index (fiber (w x)) x % j = _
      rw [(mem_filter.mp m).2]
    have bounds := cyclic (fiber σ) b eq i
    have sub : (s.filter (fun x => b x = i)).filter (fun x => w x = σ) =
        (fiber σ).filter (fun x => b x = i) := by
      ext x
      simp only [fiber,mem_filter]
      tauto
    rw [sub,sum_congr rfl (g := fun _ => (σ a).val)
      (fun x hx => by rw [(mem_filter.mp (mem_filter.mp hx).1).2]),
      sum_congr (s₁ := fiber σ) rfl (g := fun _ => (σ a).val)
        (fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,← mul_assoc]
    apply (Nat.mul_le_mul_right (σ a).val bounds).trans
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (σ a).isLt)) _
  refine ⟨b,fun a i => ?_⟩
  have h := sum_le_sum (s := univ) (fun σ _ => per σ a i)
  unfold fiber at h
  rw [← mul_sum,sum_fiberwise,sum_add_distrib,sum_fiberwise,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  exact h

#print axioms allot

end Cut.BalanceDepth
