import Cut.ManyTrim
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Fintype.Powerset

/-! Count large matchings by testing whether the sample contains all
their edges. The probability of that event depends only on the size. -/

namespace Cut.Many
open Finset Pick
noncomputable section

variable {V R : Type} [DecidableEq V] [Fintype V] [Fintype R]

def error (row : R → Finset V) (w : R → ℝ) : ℝ := ∑ x, |load row w x - 1|

theorem mass (row : R → Finset V) (width : ∀ e, (row e).card = 3) (w : R → ℝ) :
    (Fintype.card V : ℝ) ≤ 3 * (∑ e, w e) + error row w := by
  have eq : ∑ x, load row w x = 3 * (∑ e, w e) := by
    simp only [load,star,sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter]
    simp [width]
  rw [← eq,error,← sum_add_distrib]
  simpa using sum_le_sum (s := (univ : Finset V))
    (fun x _ => show (1:ℝ) ≤ load row w x + |load row w x - 1| by
      linarith [neg_le_abs (load row w x - 1)])

def Matching (row : R → Finset V) (m : ℝ) (T : Finset R) :=
  m ≤ T.card ∧ ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (row e) (row f)

variable [DecidableEq R]

omit [DecidableEq V] [Fintype V] [Fintype R] in
theorem realize {row : R → Finset V} {w : R → ℝ} (lin : LinearRows row)
    {s : R → Bool} (live : ∀ e, 0 < w e → s e = true)
    (L : List R) (ok : L.Pairwise (fun e f => Disjoint (row e) (row f)))
    (used : ∀ e ∈ L, 0 < w e) {m : ℝ} (big : m ≤ L.length) :
    ∃ T : Finset R, Matching row m T ∧ Rate.hit T s = 1 := by
  have nd : L.Nodup := by
    refine ok.imp ?_
    intro e f d h
    subst f
    exact (lin.1 e).1.ne_empty (disjoint_self.mp d)
  refine ⟨L.toFinset,⟨by rwa [List.toFinset_card_of_nodup nd],?_⟩,?_⟩
  · intro e he f hf ne
    exact ok.forall (fun _ _ h => h.symm) (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf) ne
  · apply prod_eq_one
    intro e he
    exact if_pos (live _ (used e (List.mem_toFinset.mp he)))

theorem count_sample (q : Rate) (row : R → Finset V) (w : R → ℝ)
    {a m : ℝ} (pos : 0 < a) (few : (q.draw R).avg (fun s => error row (q.take w s)) ≤ a)
    (good : ∀ s, error row (q.take w s) ≤ 2*a →
      ∃ T, Matching row m T ∧ Rate.hit T s = 1) :
    ∃ S : Finset (Finset R), S.Nonempty ∧ (∀ T ∈ S, Matching row m T) ∧
      (1:ℝ)/2 ≤ ∑ t ∈ S, q.p^t.card := by
  classical
  let S := univ.filter (Matching row m)
  let F (s : R → Bool) := ∑ T ∈ S, Rate.hit T s
  have lower : (1:ℝ) ≤ (q.draw R).avg (fun s => F s + error row (q.take w s)/(2*a)) := by
    apply Law.le_avg
    intro s _
    have nn : 0 ≤ error row (q.take w s) := sum_nonneg fun _ _ => abs_nonneg _
    by_cases small : error row (q.take w s) ≤ 2*a
    · obtain ⟨T,ok,h⟩ := good s small
      have mT : T ∈ S := mem_filter.mpr ⟨mem_univ _,ok⟩
      exact (h.symm.trans_le (single_le_sum (f := fun t => Rate.hit t s)
        (fun _ _ => Rate.hit_nonneg _ _) mT)).trans (le_add_of_nonneg_right (by positivity))
    have hh : 1 ≤ error row (q.take w s)/(2*a) :=
      (one_le_div (by positivity)).mpr (not_le.mp small).le
    exact hh.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => Rate.hit_nonneg _ _))
  simp only [Law.avg_add,div_eq_mul_inv,Law.avg_mul,F,Law.avg_sum,q.chance] at lower
  have prob : (1:ℝ)/2 ≤ ∑ t ∈ S, q.p^t.card := by
    have := (div_le_iff₀ (show (0:ℝ) < 2*a by positivity)).mpr
      (show (q.draw R).avg (fun s => error row (q.take w s)) ≤ 1/2*(2*a) by linarith)
    rw [div_eq_mul_inv] at this
    linarith
  refine ⟨S,?_,fun _ ht => (mem_filter.mp ht).2,prob⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at prob
  norm_num at prob

theorem many (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ n →
      ∀ {V R : Type} [DecidableEq V] [Fintype V] [DecidableEq R] [Fintype R]
      (row : R → Finset V) (w : R → ℝ), LinearRows row → (∀ e, (row e).card = 3) →
      (∀ e, 0 ≤ w e) → (∀ e, w e * n ≤ 3) → (∀ x, load row w x = 1) →
      Fintype.card V = 3*n →
      ∃ S : Finset (Finset R), S.Nonempty ∧ (∀ T ∈ S, Matching row ((1-11*a)*n) T) ∧
        (1:ℝ)/2 ≤ ∑ t ∈ S, (C/n)^t.card := by
  obtain ⟨η,hη,N,choose⟩ := round a ha
  let d := min η (a^2)
  have pd : 0 < d := by unfold d; positivity
  let C := 3/d
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C,pc,N,?_⟩
  intro n hn cn V R _ _ _ _ row w lin width nn sm full num
  have pn : (0:ℝ) < n := pc.trans_le cn
  let q : Rate := ⟨C/n,by positivity,div_le_one_of_le₀ cn pn.le⟩
  have small (e : R) : w e / q.p ≤ d := by
    apply (div_le_iff₀ q.pos).mpr
    change w e ≤ d*(C/n)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ pn).mpr ((sm e).trans_eq (by unfold C; field_simp))
  have few : (q.draw R).avg (fun s => error row (q.take w s)) ≤ 3*a*n := by
    unfold error load
    rw [Law.avg_sum]
    refine (sum_le_sum (s := (univ : Finset V)) (fun x _ => q.load_error
      (star row x) (full x) nn ha (fun e => (small e).trans (min_le_right _ _)))).trans ?_
    rw [sum_const,card_univ,num,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  refine count_sample q row w (by positivity) few ?_
  intro s good
  have lo (e) : 0 ≤ q.take w s e := by
    unfold Rate.take
    split
    · exact div_nonneg (nn e) q.pos.le
    exact le_rfl
  obtain ⟨f,hf,fit,cost⟩ := trim row _ lo univ
  have bound (e) : f e ≤ η := by
    apply (hf e).2.trans
    unfold Rate.take
    split
    · exact (small e).trans (min_le_left _ _)
    exact hη.le
  obtain ⟨L,hL,live,bd⟩ := choose (3*n) (by omega) row f lin (fun e => (hf e).1)
    bound (fun x => fit x (mem_univ _)) num.le
  have strong : (1-11*a)*n ≤ L.length := by
    have low := mass row width (q.take w s)
    rw [num] at low
    push_cast at low bd
    unfold error at low good
    linarith
  refine realize lin (w := f) (s := s) ?_ L hL live strong
  intro e h
  have := h.trans_le (hf e).2
  by_contra bad
  simp [Rate.take,bad] at this

#print axioms many


end
end Cut.Many
