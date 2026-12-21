import Cut.Asymptotic

/-! Uniform asymptotic inequality over graphs. Taking f=o(N) eventually
meets the displayed multiplicative threshold for every positive error. -/
namespace Cut.Spider

open Filter Topology Real List

universe u

theorem arm_total {V : Type u} {as : List (List V)} {m : ℕ}
    (h : ∀ xs ∈ as, xs.length ≤ m+1) : as.flatten.length ≤ (m+1)*as.length := by
  induction as with
  | nil => simp
  | cons xs as ih =>
    rw [flatten_cons,length_append,length_cons,Nat.mul_succ,add_comm]
    exact Nat.add_le_add (ih (fun ys hy => h ys (mem_cons_of_mem _ hy)))
      (h _ (mem_cons_self ..))

theorem Model.order {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f m : ℕ} (h : Model G f m) : Fintype.card V - 1 ≤ (m+1)*f := by
  obtain ⟨_,as,hf,hb,hv,_⟩ := h
  have hn := hv.length_eq
  rw [length_cons,Finset.length_toList,Finset.card_univ] at hn
  rw [← hn,Nat.add_sub_cancel,← hf]
  exact arm_total (fun x hx => (hb x hx).2)

theorem uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      ∀ {f m : ℕ}, G.IsTree → Model G f m → 3 ≤ f → K*f ≤ Fintype.card V-1 →
        sigma G = ⊤ ∨ ∃ r : ℕ, sigma G = ↑r ∧
          (π^2 / 12 - ε) * (f:ℝ)^2 ≤ ((Fintype.card V-1 : ℕ):ℝ) * (1+(r:ℝ)) := by
  have hp : π^2 / 12 - ε < π^2 / 12 := by linarith
  obtain ⟨L,hL⟩ := eventually_atTop.1 (coefficient_limit.eventually (lt_mem_nhds hp))
  refine ⟨L+2,?_⟩
  intro V _ G _ f m ht tree hf hK
  have h := Nat.le_of_mul_le_mul_right (hK.trans tree.order) (by omega : 0 < f)
  have hc : π^2 / 12 - ε < coefficient m := hL m (by omega)
  classical
  by_cases hn : ∃ r : ℕ, Attains G r
  · have eq : sigma G = ↑(Nat.find hn) := by simp [sigma,hn]
    exact Or.inr ⟨_,eq,(mul_le_mul_of_nonneg_right hc.le (sq_nonneg _)).trans
      (sigma_coefficient ht tree (by omega) _ eq)⟩
  · exact Or.inl (by simp [sigma,hn])

end Cut.Spider

#print axioms Cut.Spider.uniform
