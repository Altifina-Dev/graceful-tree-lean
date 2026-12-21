import Cut.Many

/-! The exact logarithmic asymptotic. We count the restrictions to
the first p indices, so choices of values outside the interval do
not increase the count. The sum column is determined by the map. -/

namespace Cut.Exchange
open Finset Filter
open scoped Topology
noncomputable section

open scoped Classical in
def admissibleSet (p : ℕ) : Finset (Fin p → Fin p) :=
  univ.filter fun f => ∃ w, Admissible p (p/2) w ∧ ∀ i : Fin p, w i = (f i).val

def matchingCount (p : ℕ) := (admissibleSet p).card

theorem restrictions {p r : ℕ} (width : p = 2*r+1)
    {S : Finset (ℕ → ℕ)} (ok : ∀ w ∈ S, Admissible p r w)
    (sep : ∀ f ∈ S, ∀ g ∈ S, (∀ i < p, f i = g i) → f = g) :
    S.card ≤ matchingCount p := by
  classical
  have bound (f : ↥S) (i : Fin p) : f.val i < p := by
    have m := (ok _ f.property).perm.subset
      (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    exact List.mem_range.mp m
  let code : ↥S → (Fin p → Fin p) := fun f i => ⟨f.val i,bound f i⟩
  have legal (f : ↥S) : code f ∈ admissibleSet p := by
    unfold admissibleSet
    refine mem_filter.mpr ⟨mem_univ _,f.val,?_,fun _ => rfl⟩
    rw [show p/2 = r by omega]
    exact ok _ f.property
  have inj : Function.Injective code := by
    intro f g e
    refine Subtype.ext (sep _ f.property _ g.property ?_)
    intro i hi
    exact congrArg Fin.val (congrFun e ⟨i,hi⟩)
  have size := card_le_card_of_injOn code (s := univ) (t := admissibleSet p)
    (fun f _ => legal f) inj.injOn
  rwa [card_univ,Fintype.card_coe] at size

theorem matchingCount_bounds (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ p r : ℕ, p = 2*r+1 → n₀ ≤ p →
      0 < matchingCount p ∧ (1-ε)*p*Real.log p ≤ Real.log (matchingCount p) ∧
        Real.log (matchingCount p) ≤ p*Real.log p := by
  obtain ⟨n,h⟩ := many_admissible ε he
  refine ⟨n,?_⟩
  intro p r hp big
  obtain ⟨S,ne,ok,sep,low⟩ := h p r hp big
  have lower := restrictions hp ok sep
  have pos := (card_pos.mpr ne).trans_le lower
  refine ⟨pos,low.trans (Real.log_le_log (by exact_mod_cast card_pos.mpr ne)
    (by exact_mod_cast lower)),?_⟩
  have cap : matchingCount p ≤ p^p := by
    have := card_le_univ (admissibleSet p)
    rwa [Fintype.card_fun,Fintype.card_fin] at this
  have le := Real.log_le_log (by exact_mod_cast pos : (0:ℝ) < matchingCount p)
    (by exact_mod_cast cap : (matchingCount p:ℝ) ≤ (p:ℝ)^p)
  rwa [Real.log_pow] at le

theorem matchingCount_limit :
    Tendsto (fun r : ℕ => Real.log (matchingCount (2*r+1)) /
      (((2*r+1:ℕ):ℝ)*Real.log (2*r+1:ℕ))) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,h⟩ := matchingCount_bounds (ε/2) (by positivity)
  refine eventually_atTop.mpr ⟨N+1,?_⟩
  intro r hr
  let p := 2*r+1
  obtain ⟨_,lo,hi⟩ := h p r rfl (by unfold p; omega)
  have ne : (1:ℝ) < p := by exact_mod_cast (show 1 < p by unfold p; omega)
  have pos := mul_pos (zero_lt_one.trans ne) (Real.log_pos ne)
  have l := (le_div_iff₀ pos).mpr (show (1-ε/2)*(p*Real.log p) ≤ Real.log (matchingCount p)
    by rwa [← mul_assoc])
  have u := (div_le_iff₀ pos).mpr (show Real.log (matchingCount p) ≤ 1*(p*Real.log p)
    by rwa [one_mul])
  change dist (Real.log (matchingCount p) / (p*Real.log p)) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms matchingCount_limit

end
end Cut.Exchange
