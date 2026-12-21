import Cut.MixPlaceBuy

/-!
The proposals have already passed the tests internal to each
component. Allow an additional restriction and one common factor
on the surviving weights. All upper bounds persist.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}

structure Setting (P : Plan V J C W path) (S : Type*) (M B : ℕ) where
  site : S → ℤ
  simple : Function.Injective site
  positive : 0 < B
  range : P.d.H = M+1
  zero : Bool
  bundled : zero = true → P.Bundled
  keep : C → Result V W → Prop
  scale : ℝ
  pos : 0 ≤ scale
  small : scale ≤ 1

abbrev Choice (V C W : Type*) := Σ _ : C, Result V W

namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def sheet : Sheet (Choice V C W) C M B s.site path where
  rows := univ.sigma fun i => (P.rows i).filter (s.keep i)
  order e := order P s.site M B s.zero e.1 e.2
  cost e := s.scale*P.repaired.mass e.2
  pos _ m := mul_nonneg s.pos (P.row_nonneg (mem_filter.mp (mem_sigma.mp m).2).1)
  valid _ m := MixPlace.valid P s.site s.simple s.range (mem_filter.mp (mem_sigma.mp m).2).1

theorem mem_sheet {e : Choice V C W} :
    e ∈ s.sheet.rows ↔ e.2 ∈ P.rows e.1 ∧ s.keep e.1 e.2 := by
  simp [sheet]

theorem mass (f : Choice V C W → Prop) :
    s.sheet.mass f = s.scale * ∑ i, P.weight i (fun z => s.keep i z ∧ f ⟨i,z⟩) := by
  rw [Sheet.mass,sheet]
  dsimp only
  rw [sum_sigma,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_filter,Plan.weight,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : s.keep i z <;> simp [h,mul_assoc]

theorem scale_bound {f : Choice V C W → Prop} (g : C → Result V W → Prop)
    (imp : ∀ i, ∀ z ∈ P.rows i, s.keep i z → f ⟨i,z⟩ → g i z) :
    s.sheet.mass f ≤ s.scale * ∑ i, P.weight i (g i) := by
  rw [s.mass f]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    P.weight_mono i fun z m h => imp i z m h.1 h.2) s.pos

theorem upper {f : Choice V C W → Prop} (g : C → Result V W → Prop)
    (imp : ∀ i, ∀ z ∈ P.rows i, s.keep i z → f ⟨i,z⟩ → g i z) :
    s.sheet.mass f ≤ ∑ i, P.weight i (g i) := by
  refine (s.scale_bound g imp).trans (mul_le_of_le_one_left ?_ s.small)
  refine sum_nonneg fun i _ => ?_
  rw [P.weight_eq]
  exact (MixMenu.prob_bounds _ _).1

theorem component (i : C) :
    s.sheet.mass (fun e => i = (s.sheet.order e).component) ≤ 1 := by
  refine (s.upper (fun x _ => i = x) (fun _ _ _ _ h => h)).trans ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · exact (P.weight_le _ _).trans (MixMenu.prob_bounds _ _).2
  intro j _ ne
  simp [Plan.weight,ne.symm]

theorem narrow {b : ℕ} (size : ∀ i, (P.block i).card + (P.arcs i).card +
    (P.windows i).card + 1 ≤ b) : s.sheet.table.Narrow b := by
  apply s.sheet.narrow
  intro e _
  exact (Nat.add_le_add_right (need_size P) 1).trans (size e.1)

#print axioms component
#print axioms upper

end Setting
end
end Cut.MixPlace
