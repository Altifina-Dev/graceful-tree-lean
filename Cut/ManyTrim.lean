import Cut.ManySample

/-! Scale down incident masses at overloaded vertices, one vertex at
a time. The total discard is charged to the initial excesses. -/

namespace Cut.Many
open Finset Pick
noncomputable section

variable {V R : Type} [DecidableEq V] [Fintype R]
    (row : R → Finset V) (w : R → ℝ)

def star (x : V) := univ.filter (fun e => x ∈ row e)
def load (x : V) := ∑ e ∈ star row x, w e

theorem trim (nn : ∀ e, 0 ≤ w e) (S : Finset V) :
    ∃ f : R → ℝ, (∀ e, 0 ≤ f e ∧ f e ≤ w e) ∧ (∀ x ∈ S, load row f x ≤ 1) ∧
      (∑ e, w e) ≤ (∑ e, f e) + ∑ x ∈ S, |load row w x - 1| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨w,fun e => ⟨nn e,le_rfl⟩,by simp,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨g,good,fit,cost⟩ := ih
    rw [sum_insert hx]
    by_cases ok : load row g x ≤ 1
    · exact ⟨g,good,fun y hy => (mem_insert.mp hy).elim (fun h => h.symm ▸ ok) (fit y),by linarith [abs_nonneg (load row w x - 1)]⟩
    let d := load row g x
    have big : 1 < d := lt_of_not_ge ok
    let f : R → ℝ := fun e => if e ∈ star row x then g e / d else g e
    have fp (e : R) : 0 ≤ f e ∧ f e ≤ g e := by
      unfold f
      split
      · exact ⟨div_nonneg (good e).1 (by linarith),div_le_self (good e).1 big.le⟩
      exact ⟨(good e).1,le_rfl⟩
    have exactFit : load row f x = 1 := by
      rw [load,sum_congr rfl (f := f) (g := fun e => g e / d) (fun e he => if_pos he)]
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv]
      exact div_self (show d ≠ 0 by linarith)
    refine ⟨f,fun e => ⟨(fp e).1,(fp e).2.trans (good e).2⟩,fun y hy =>
      (mem_insert.mp hy).elim (fun h => h.symm ▸ exactFit.le) (fun h =>
        (sum_le_sum (fun e _ => (fp e).2)).trans (fit y h)),?_⟩
    have diff : (∑ e, g e) - (∑ e, f e) = d - 1 := by
      rw [← sum_sub_distrib,← sum_subset (subset_univ (star row x))
        (fun e _ h => show g e - f e = 0 by simp [f,h]),sum_sub_distrib]
      exact congrArg (d - ·) exactFit
    have h : d ≤ load row w x := sum_le_sum (fun e _ => (good e).2)
    linarith [le_abs_self (load row w x - 1)]

def LinearRows : Prop := (∀ e, (row e).Nonempty ∧ (row e).card ≤ 3) ∧
  ∀ x y, y ≠ x → ∀ e f, x ∈ row e → y ∈ row e → x ∈ row f → y ∈ row f → e = f

def table (nn : ∀ e, 0 ≤ w e) (lin : LinearRows row) : Table V R where
  rows := univ.filter fun e => 0 < w e
  row := row
  near x := {x}
  w := w
  self x := mem_singleton_self x
  symm _ _ h := mem_singleton.mpr (mem_singleton.mp h).symm
  nonneg e _ := nn e
  nonempty e _ := (lin.1 e).1
  separate _ _ _ _ _ _ h := mem_singleton.mp h

variable {row w} (nn : ∀ e, 0 ≤ w e) (lin : LinearRows row)

theorem sparse {η : ℝ} (pos : 0 ≤ η) (sm : ∀ e, w e ≤ η)
    (fit : ∀ x, load row w x ≤ 1) : (table row w nn lin).Sparse 3 1 η := by
  let P := table row w nn lin
  refine ⟨fun e _ => (lin.1 e).2,fun _ => (card_singleton _).le,?_,?_,pos⟩
  · intro x
    have sub : P.through x ⊆ star row x :=
      fun e he => mem_filter.mpr ⟨mem_univ _,(Table.mem_through.mp he).2⟩
    exact ⟨sum_nonneg (fun e _ => nn e),
      (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => nn e)).trans (fit x)⟩
  · intro x y ne
    let S := (P.through x).filter (fun e => y ∈ P.row e)
    have cap : S.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro e he f hf
      obtain ⟨he,hy⟩ := mem_filter.mp he
      obtain ⟨hf,hy'⟩ := mem_filter.mp hf
      exact lin.2 x y ne e f (Table.mem_through.mp he).2 hy (Table.mem_through.mp hf).2 hy'
    refine (sum_le_sum (s := S) (fun e _ => sm e)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left pos (by exact_mod_cast cap)

variable [Fintype V]

theorem round (δ : ℝ) (pos : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {V R : Type} [DecidableEq V] [Fintype V] [Fintype R]
      (row : R → Finset V) (w : R → ℝ), LinearRows row → (∀ e, 0 ≤ w e) →
      (∀ e, w e ≤ η) → (∀ x, load row w x ≤ 1) → Fintype.card V ≤ n →
      ∃ L : List R, L.Pairwise (fun e f => Disjoint (row e) (row f)) ∧
        (∀ e ∈ L, 0 < w e) ∧ (∑ e, w e) ≤ L.length + δ*n := by
  obtain ⟨η,hη,N,choose⟩ := Table.selection.{0,0,0,0,0,0} 3 1 0 1 δ zero_le_one pos
  refine ⟨η,hη,N,?_⟩
  intro n hn V R _ _ _ row w lin nn sm fit size
  let P := table row w nn lin
  let u : Empty → Law Unit := fun e => e.elim
  let ready : (Empty → Unit) → Finset V := fun _ => univ
  have init : P.Initial u ready (fun _ => ∅) (fun _ => 1) :=
    ⟨fun _ _ _ _ _ _ => Iff.rfl,fun _ _ _ => disjoint_empty_left _,fun _ => by simp [ready]⟩
  have sp := sparse nn lin hη.le sm fit
  obtain ⟨_,_,s,legal,score,_⟩ := choose n hn P u ready _ _ ({()} : Finset Unit)
    (fun _ _ => 1) (∅ : Finset Unit) (fun _ _ => 0) sp init (fun x => (sp.load x).2)
    (fun _ _ => ⟨fun _ _ => by norm_num,zero_le_one⟩)
    (fun i => i.elim) size (by simp) (by simp)
  have bd := (abs_le.mp (score () (mem_singleton_self _))).1
  have total : P.total (fun _ => 1) = ∑ e, w e := by
    simp only [Table.total,mul_one]
    exact sum_subset (subset_univ P.rows) (fun e _ he => le_antisymm
      (not_lt.mp (fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩))) (nn e))
  have len : Table.score (fun _ => 1) s = (s.2.length : ℝ) := by
    unfold Table.score
    simp
  rw [total,len] at bd
  exact ⟨s.2,legal.2.2,fun e he => (mem_filter.mp (legal.2.1 e he).1).2,by linarith⟩

#print axioms trim
#print axioms round

end
end Cut.Many
