import Cut.MixPlaceApplies

/-!
Choose all the thresholds used after fixing the spacing. The
height and frequency conditions cost one bound on the number
of sites. The threshold on the full tree order comes last.
-/

namespace Cut.MixPlace
open G57 MixSupply MixClose MixOpen MixWeight MixInput Finset
open scoped Classical
noncomputable section

universe v

set_option maxHeartbeats 1600000 in
theorem apply_late {p bias d j Δ z : ℕ} {α τ δ ε : ℝ} {r : ℕ}
    (scales : ∀ M : ℤ, 10^21 ≤ M → MixMark.Scale M (M / 10^12) r)
    {c : MixMenu.Rates (MixMark.width r)}
    (slack : 0 < α) (thin : α ≤ 1) (spare : ∀ H : ℤ, ∀ l : ℕ, H ≤ (p:ℤ)*l → 2*α*H ≤ (l:ℝ))
    (rate : 0 < τ) (small : τ ≤ 2*α) (tiny : 384*bias*τ ≤ α^2)
    (modest : Modest c α τ) (acc : Accuracy c d δ) (pos : 0 < ε)
    (et : 30000*ε ≤ 1) (lo : 10000*ε ≤ α) (hi : 180000*ε ≤ δ/2)
    (cost : 1 ≤ ε*j) (cash : 1 ≤ late Δ c.ψ δ*z) (L q : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ K : ℕ, ∃ m : ℕ, 0 < m ∧ Applies.{v} p bias d j Δ z L q t K m := by
  have wp := (frequency_bounds pos q).1
  obtain ⟨t,tp,site⟩ := sites_bound L wp
  refine ⟨t,tp,fun K => ?_⟩
  let k := 2*K
  obtain ⟨m₁,check⟩ := large q k pos rate wp
  obtain ⟨m₂,mp,complete⟩ := finish.{v} k Δ L q (constant (τ/2) (frequency ε q)) acc
  let m := m₁+m₂+10^21
  refine ⟨m,by unfold m; omega,?_⟩
  intro M big path T F A y S X G b u l a e mobile H V Y f supply sites size sound center
    sparse menu regular later loss limits layouts rosters
  have lim := limits c.ψ δ ε pos (by linarith only [pos,hi]) c.pos cost cash
  have cut := lim.cut
  have n := lim.limits.narrow
  have upper : T.size ≤ 2*M := by omega
  have scale := scales M (by unfold m at big; omega)
  obtain ⟨p₀⟩ := MixMark.choose_library path scale
  obtain ⟨t₀,valid,marks⟩ := modest.measure p₀ rate
  have R := check M u (by unfold m at big; omega) (by omega)
  have pay : 2*α*(M+1) ≤ (l:ℝ) := by
    have le : M+1 ≤ p*l := by omega
    simpa using spare (M+1) l (by exact_mod_cast le)
  obtain ⟨Q,B,sizes,link⟩ := layouts _ (R.windows_fit pay small)
  have h := MixWeight.ready Q size loss (Census.count link regular sound) lim le_rfl
    slack thin rate tiny pay (Fintype.card_fin _) sizes sparse center pos et
    (site _ _ _ upper sites)
    (D := p₀.measure c t₀) (γ := τ/60000)
    (by simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,add_sub_cancel_right] using valid)
    (by positivity) (by linarith only) marks R
  have model := link.model h regular
  obtain ⟨zero,bun,sp⟩ := link.supplies h
  obtain ⟨f₀,off⟩ := rosters _ h.build model
  have div : T.size/m ≤ T.size/m₂ := Nat.div_le_div_left (by unfold m; omega) mp
  have outside : (((F.P ∪ mobile)ᶜ).card:ℝ) ≤ δ/2*M :=
    (Nat.cast_le.mpr loss.count).trans lim.outside
  have count : (fixed T F.P F.p M).card ≤ F.P.card :=
    (card_filter_le _ _).trans card_image_le
  exact complete M (by unfold m at big; omega) (F := F) (zero := zero) p₀ t₀
    (P := h.build) f₀ B (h.accurate R.screen) bun rfl modest.limited rfl (sizes.plenty h.ratios)
    lo (ξ := α/48) (by linarith only [slack]) (by linarith only) modest.thin sizes.free (sizes.large h.ratios)
    (fun a ha => (off a ha).trans div) (fun g a => (sp g a).trans div) lim.cut hi size
    sound sparse menu lim.limits count le_rfl outside regular later model (link.same h)

#print axioms apply_late

end
end Cut.MixPlace
