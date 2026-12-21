import Cut.MixWeightLaw

/-! Uniform atom bounds for all old laws, including split ranks. -/

noncomputable section
namespace Cut.MixWeight
open Finset

variable {H k : ℤ}

private theorem base_atom (h : 0 < H) (f : ℤ → ℤ)
    (pair : ∃ a b : ℤ, ∀ n, f n = k → n = a ∨ n = b) :
    base H (fun x => hit k (f x)) ≤ 2/(H : ℝ) := by
  obtain ⟨a,b,e⟩ := pair
  have sub : (ranks H).filter (fun x => f x = k) ⊆ {a,b} := by
    intro x hx
    simpa using e x (mem_filter.mp hx).2
  have card : ((ranks H).filter (fun x => f x = k)).card ≤ 2 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
  have size : (((ranks H).filter (fun x => f x = k)).card : ℝ) ≤ 2 := by exact_mod_cast card
  simp only [base,← mul_sum,hit,sum_boole]
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right size (by positivity)

private theorem atom_sum (H k : ℤ) (f : ℤ → ℤ) :
    ∑ n ∈ samples H, weight H n * hit k (f n) = atom H f k := by
  simp [hit,atom,sum_filter]

private theorem after_bound (h : 0 < H) (A : Trade) (k : ℤ) :
    atom H (A.after H) k ≤ 24/(H : ℝ) := by
  let f := fold H A.newCode
  have cmp : atom H (A.after H) k ≤ atom H f (k-1) + atom H f k + atom H f (k+1) := by
    simp only [atom,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro n mn
    have := (weight_bounds h mn).1
    have e : |A.after H n - f n| ≤ 1 := A.new_close H n
    rw [abs_le] at e
    split_ifs <;> first | omega | linarith
  have u := fold_atom A.new_code h
  exact cmp.trans ((add_le_add (add_le_add (u _) (u _)) (u _)).trans (le_of_eq (by ring)))

private theorem plain_point (h : 0 < H) (k : ℤ) :
    base H (hit k) ≤ 2/(H : ℝ) :=
  base_atom (k := k) h id ⟨k,k,fun _ e => .inl e⟩

private theorem paired_point (h : 0 < H) (k : ℤ) :
    base H (fun x => hit k |H-1-x-x|) ≤ 2/(H : ℝ) :=
  base_atom (k := k) h (fun x => |H-1-x-x|) ⟨(H-1-k)/2,(H-1+k)/2,
    fun n e => by simp only [abs_eq_max_neg] at e; omega⟩

private theorem separate_point (h : 0 < H) (k : ℤ) :
    base H (fun x => base H (fun y => hit k |x-y|)) ≤ 2/(H : ℝ) := by
  have inner (x : ℤ) : base H (fun y => hit k |x-y|) ≤ 2/(H : ℝ) :=
    base_atom (k := k) h (fun y => |x-y|) ⟨x-k,x+k,fun y e => by simp only [abs_eq_max_neg] at e; omega⟩
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  have step (x : ℤ) (_ : x ∈ ranks H) :=
    mul_le_mul_of_nonneg_left (inner x) (show (0:ℝ) ≤ 1/H by positivity)
  apply (sum_le_sum step).trans
  rw [sum_const,nsmul_eq_mul,rank_card h.le]
  exact le_of_eq (by field_simp)

theorem Law.point {l : Law} (u : l.Good) (h : 0 < H) : Point H (Law.mass H l) (5/(H : ℝ)) := by
  intro j _
  have pos : 0 < (H : ℝ) := by exact_mod_cast h
  have two : (2 : ℝ)/H ≤ 5/H := div_le_div_of_nonneg_right (by norm_num) pos.le
  refine ⟨Law.nonneg u h j,?_⟩
  cases l with
  | plain => exact (plain_point h j).trans two
  | paired => exact (paired_point h j).trans two
  | separate => exact (separate_point h j).trans two
  | moved A i r c =>
    have step {q₁ v w : ℝ} (p : q₁ ≤ 2/(H : ℝ)) (q : v ≤ 24/(H : ℝ)) (b : 0 ≤ w) :
        q₁ + r*(v-w) ≤ 5/(H : ℝ) := by
      have max : r*(24/(H : ℝ)) ≤ 3/H := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ pos.le
        linarith only [u.2]
      apply (add_le_add p (le_trans (mul_le_mul_of_nonneg_left
        (le_trans (sub_le_self _ b) q) u.1) max)).trans
      exact le_of_eq (by ring)
    cases c with
    | false =>
      simp only [Law.mass,Law.test,Bool.false_eq_true,↓reduceIte,Trade.evaluate,
        Trade.updated]
      rw [atom_sum,atom_sum]
      exact step (paired_point h j) (after_bound h A j) (atom_nonneg h)
    | true =>
      simp only [Law.mass,Law.test,↓reduceIte,Trade.evaluate]
      rw [atom_sum,atom_sum]
      exact step (plain_point h j) ((A.rank_atom (!i) h j).trans
        (div_le_div_of_nonneg_right (by norm_num) pos.le)) (atom_nonneg h)

#print axioms Law.point

end Cut.MixWeight
