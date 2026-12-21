import Cut.MixPlaceBorder

/-!
Bound the weight removed in the second screen before rescaling.
The same loss may be charged against every score.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}
namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def loss := ∑ i, P.weight i (fun z => ¬s.keep i z)

omit [Fintype S] in
theorem loss_nonneg : 0 ≤ s.loss := by
  refine sum_nonneg fun i _ => ?_
  rw [P.weight_eq]
  exact (MixMenu.prob_bounds _ _).1

omit [Fintype S] in
theorem loss_bound {ban : Finset C} {t : ℕ} (a : s.Affordable)
    (keep : s.keep = allow P M B t ban) :
    s.loss ≤ ban.card + (border M B t).card * (2:ℝ) := by
  let G (i : C) (j : ℤ) (z : Result V W) := ∃ x ∈ P.block i, P.labelEvent x j z
  let F (i : C) (z : Result V W) := ∃ j ∈ border M B t, G i j z
  have aux (i : C) : P.weight i (fun z => ¬s.keep i z) ≤
      MixMenu.hit (i ∈ ban) + ∑ j ∈ border M B t, P.weight i (G i j) := by
    refine le_trans (b := P.weight i (fun z => i ∈ ban ∨ F i z))
      (P.weight_mono i ?_) ((P.weight_add i (fun _ => i ∈ ban) (F i)).trans
        (add_le_add ?_ (P.weight_cover i _ (G i) (fun _ _ h => h))))
    · intro z _ h
      rw [keep] at h
      refine or_iff_not_imp_left.mpr fun ok => ?_
      by_contra miss
      exact h ⟨ok,fun x b p m => miss ⟨z.label x,m,x,b,p,rfl⟩⟩
    refine (P.weight_le _ _).trans ?_
    exact le_of_eq (Pick.Law.avg_const _ _)
  have f : ∑ i, MixMenu.hit (i ∈ ban) = (ban.card : ℝ) := by
    have h : (∑ i, MixMenu.hit (i ∈ ban)) = ∑ _i ∈ univ.filter (· ∈ ban), (1:ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases m : i ∈ ban <;> simp [m]
    simpa using h
  refine (sum_le_sum (s := univ) (fun i _ => aux i)).trans ?_
  rw [sum_add_distrib,f,sum_comm]
  have h := sum_le_sum (s := border M B t) (fun j _ => s.loss_label a j)
  rw [sum_const,nsmul_eq_mul] at h
  exact add_le_add le_rfl h

#print axioms loss_bound

end Setting
end
end Cut.MixPlace
