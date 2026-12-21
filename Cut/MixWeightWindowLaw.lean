import Cut.MixWeightMiddle

/-! Conditional complete-window law before reserving any anchors. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def indicator {A : Type*} [DecidableEq A] (a b : A) : ℝ := if b = a then 1 else 0

theorem expectation_indicator {A : Type*} [DecidableEq A] (p : Pick.Law A) (a : A) :
    p.avg (indicator a) = if a ∈ p.supp then p.mass a else 0 := by
  simp [Pick.Law.avg,indicator,mul_ite]

theorem prod_hit {I : Type*} [Fintype I] [DecidableEq (I → ℤ)] (z u : I → ℤ) :
    indicator z u = ∏ i, hit (z i) (u i) := by
  by_cases e : u = z
  · simp [indicator,hit,e]
  have h : ∃ i, u i ≠ z i := by
    by_contra! h
    exact e (funext h)
  obtain ⟨i,hi⟩ := h
  rw [indicator,if_neg e]
  exact (prod_eq_zero (mem_univ i) (show hit (z i) (u i) = 0 from if_neg hi)).symm

namespace Draw
variable (d : Draw)

def window (path : Bool) (e : ℤ) : Pick.Law (Tuple path) :=
  Pick.menus (fun _ : Pos path => d.entry e)

def probability {path : Bool} (e : ℤ) (z : Tuple path) :=
  ∏ i : Pos path, (d.entry e).avg (hit (z i))

variable {path : Bool} {e : ℤ} {z : Tuple path}

theorem prob_eq (e : ℤ) (z : Tuple path) :
    d.probability e z =
      if z ∈ (d.window path e).supp then (d.window path e).mass z else 0 := by
  rw [← expectation_indicator]
  have h := read_set (fun _ : Pos path => d.entry e) univ id
    (fun _ _ _ _ eq => eq) (fun i => hit (z i))
  rw [← show (fun u : Tuple path => ∏ i, hit (z i) (u i)) = indicator z from
    funext (fun u => (prod_hit z u).symm)]
  exact h.symm

theorem prob_low (r : d.R < d.H) (he : Middle d.R e) (hz : z ∈ box path d.H) :
    (1/(5*(d.H : ℝ)))^arity path ≤ d.probability e z := by
  have h := d.h
  have eq := prod_le_prod (s := (univ : Finset (Pos path)))
    (f := fun _ => 1/(5*(d.H : ℝ))) (g := fun i => (d.entry e).avg (hit (z i)))
    (fun _ _ => by positivity) (fun i _ => d.entry_lower r he (mem_box.mp hz i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using eq

theorem prob_high (e : ℤ) (z : Tuple path) :
    d.probability e z ≤ (1/(d.H : ℝ))^arity path := by
  have eq := prod_le_prod (s := (univ : Finset (Pos path)))
    (f := fun i => (d.entry e).avg (hit (z i))) (g := fun _ => 1/(d.H : ℝ))
    (fun i _ => atomAt_nonneg _ id (z i)) (fun i _ => d.entry_upper e (z i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using eq

theorem window_mem (r : d.R < d.H) (he : Middle d.R e) (hz : z ∈ box path d.H) :
    z ∈ (d.window path e).supp := by
  by_contra n
  have b := d.prob_low r he hz
  rw [d.prob_eq,if_neg n] at b
  have := d.h
  exact (not_lt_of_ge b) (by positivity)

#print axioms window_mem
end Draw

end Cut.MixWeight
