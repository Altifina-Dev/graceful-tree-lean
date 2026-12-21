import Cut.MixMarkAccepted
import Cut.MixWeightResults

/-!
Project the same row measure to labels and lengths. A pending
anchor has one possible second endpoint, determined by the gap.
The distance calculation uses all successive steps of a window.
-/

namespace Cut.MixMark
open MixRepair MixWeight Finset
open scoped Classical
noncomputable section

def head (path : Bool) (M a : ℤ) := Asset.anchor a (if path then a + gap M else a)

def rowHits (path : Bool) (a : Asset) (u : Row) :=
  ((u.assets path).map (fun x => MixMenu.hit (a = x))).sum

variable {path : Bool} {M : ℤ} {D : Reserve path}

theorem interchange {I : Type*} (s : Finset I) (f : I → Row → ℝ) :
    (∑ i ∈ s, D.rows (f i)) = D.rows (fun u => ∑ i ∈ s, f i u) := by
  have swap (xs : List Row) : (xs.map (fun u => ∑ i ∈ s, f i u)).sum =
      ∑ i ∈ s, (xs.map (f i)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
  simp only [Reserve.rows,sum_add_distrib,← mul_sum,swap]

theorem steps2 (u : Row) (j : ℤ) :
    (∑ i : Step false, hit j |tuple false u i.val.2-tuple false u i.val.1|) =
      rowHits false (.length j) u := by
  let a : Step false := ⟨(⟨0,by decide⟩,⟨1,by decide⟩),rfl⟩
  have e : (univ : Finset (Step false)) = {a} := by decide
  rw [e,sum_singleton]
  simp [a,tuple,rowHits,Row.assets,MixMenu.hit,hit,eq_comm]

theorem steps4 (u : Row) (j : ℤ) :
    (∑ i : Step true, hit j |tuple true u i.val.2-tuple true u i.val.1|) =
      rowHits true (.length j) u := by
  let a : Step true := ⟨(⟨0,by decide⟩,⟨1,by decide⟩),rfl⟩
  let b : Step true := ⟨(⟨1,by decide⟩,⟨2,by decide⟩),rfl⟩
  let c : Step true := ⟨(⟨2,by decide⟩,⟨3,by decide⟩),rfl⟩
  have e : (univ : Finset (Step true)) = {a,b,c} := by decide
  rw [e,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp [a,b,c,tuple,rowHits,Row.assets,MixMenu.hit,hit,eq_comm]

theorem fee_projection (j : ℤ) :
    Windows.stepLoss D (hit j) = D.rows (rowHits path (.length j)) := by
  unfold Windows.stepLoss
  rw [interchange]
  exact D.rows_congr fun u _ => by cases path; exact steps2 u j; exact steps4 u j

#print axioms fee_projection

end
end Cut.MixMark
