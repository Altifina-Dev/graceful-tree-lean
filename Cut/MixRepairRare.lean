import Cut.MixRepairEligible

/-!
For a one-parameter family, count the exceptional seeds by adding
one for each proper linear equation. An equality of absolute values
costs two such equations.
-/

namespace Cut.MixRepair
open Rotation Finset
open scoped Classical

def Except (n : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ T : Finset ℤ, (∀ s ∈ T, ¬ P s) → T.card ≤ n

def Proper (f g : ℤ → ℤ) := ∀ s t, f s = g s → f t = g t → s = t

variable {P Q : ℤ → Prop} {n m : ℕ} {f g : ℤ → ℤ}

private theorem split_filter (T : Finset ℤ) (P : ℤ → Prop) :
    T.card ≤ (T.filter P).card + (T.filter (fun s => ¬ P s)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro s hs
  by_cases h : P s
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)

theorem Except.and (a : Except n P) (b : Except m Q) :
    Except (n+m) (fun s => P s ∧ Q s) := by
  intro T bad
  have x := a (T.filter (fun s => ¬ P s)) (fun _ hs => (mem_filter.mp hs).2)
  have y := b (T.filter P) (fun s hs h => bad s (mem_filter.mp hs).1 ⟨(mem_filter.mp hs).2,h⟩)
  have e := split_filter T P
  omega

theorem Except.relax (a : Except n P) (sm : n ≤ m) : Except m P :=
  fun T h => (a T h).trans sm

theorem Except.count (a : Except n P) (T : Finset ℤ) :
    T.card ≤ (T.filter P).card+n := by
  have h := a (T.filter (fun s => ¬ P s)) (fun _ hs => (mem_filter.mp hs).2)
  have e := split_filter T P
  omega

theorem Proper.avoid (a : Proper f g) : Except 1 (fun s => f s ≠ g s) := by
  intro T bad
  exact card_le_one.mpr (fun s hs t ht => a s t (not_ne_iff.mp (bad s hs))
    (not_ne_iff.mp (bad t ht)))

theorem Proper.abs (a : Proper f g) (b : Proper f (fun s => -g s)) :
    Except 2 (fun s => |f s| ≠ |g s|) := by
  intro T bad
  refine a.avoid.and b.avoid T ?_
  intro s _hs h
  have ab := not_ne_iff.mp (bad s _hs)
  rw [abs_eq_max_neg,abs_eq_max_neg] at ab
  obtain ⟨x,y⟩ := h
  omega

theorem proper_leaf {u : ℤ → Row}
    (ax : Proper (fun s => (u s).a) (fun s => (u s).x))
    (left : Proper (fun s => (u s).a) (fun s => (u s).x-(u s).a))
    (right : Proper (fun s => (u s).a) (fun s => -((u s).x-(u s).a))) :
    Except 3 (fun s => Apart false (u s)) := by
  refine ax.avoid.and (m := 2) (Q := fun s => (u s).a ≠ |(u s).x-(u s).a|) ?_
  intro T bad
  refine left.avoid.and right.avoid T ?_
  intro s hs h
  have ab := not_ne_iff.mp (bad s hs)
  rw [abs_eq_max_neg] at ab
  obtain ⟨x,y⟩ := h
  omega

theorem proper_path {u : ℤ → Row}
    (ax : Proper (fun s => (u s).a) (fun s => (u s).x))
    (ay : Proper (fun s => (u s).a) (fun s => (u s).y))
    (bx : Proper (fun s => (u s).b) (fun s => (u s).x))
    (by' : Proper (fun s => (u s).b) (fun s => (u s).y))
    (xy : Proper (fun s => (u s).x) (fun s => (u s).y))
    (fi : Proper (fun s => (u s).x-(u s).a) (fun s => (u s).y-(u s).x))
    (fi' : Proper (fun s => (u s).x-(u s).a) (fun s => -((u s).y-(u s).x)))
    (fj : Proper (fun s => (u s).x-(u s).a) (fun s => (u s).b-(u s).y))
    (fj' : Proper (fun s => (u s).x-(u s).a) (fun s => -((u s).b-(u s).y)))
    (ij : Proper (fun s => (u s).y-(u s).x) (fun s => (u s).b-(u s).y))
    (ij' : Proper (fun s => (u s).y-(u s).x) (fun s => -((u s).b-(u s).y))) :
    Except 11 (fun s => Apart true (u s)) :=
  ax.avoid.and (ay.avoid.and (bx.avoid.and (by'.avoid.and (xy.avoid.and
    ((fi.abs fi').and ((fj.abs fj').and (ij.abs ij')))))))

#print axioms proper_path
#print axioms proper_leaf

end Cut.MixRepair
