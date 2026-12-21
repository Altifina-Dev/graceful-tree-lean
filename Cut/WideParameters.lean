import Cut.WideDirect
import Cut.WideLayout

/-!
Select the placement parameters once at B₀. A larger B changes the
strip schedule but keeps all separation and capacity inequalities.
-/

namespace Cut.Join.Grid.Width

open G57 Opening.Prepare

variable {m K J B₀ B E h g M W Q n D R G N : ℕ} {p : SkeletonShape m}
    {L : ChainLengths m} {I : Initial L p K J B E h g M}

theorem wider (cfg : Fixed D R K B₀ h W Q J E g n) (root : p.Rooted) (hm : 3 ≤ m)
    (lo : B₀ ≤ B) (budget : B = B₀ ∨ 32768*B*(Nat.log 2 N + 1) ≤ h) :
    Conditions J B h W Q n R ∧ Parameters p K J B E h g W Q := by
  have c := cfg.conditions
  have a := cfg.grid p root hm
  have b := a.bands
  have height : 2048*B ≤ h := by
    rcases budget with rfl | big
    · exact c.height
    · have : 32768*B ≤ h := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans big
      omega
  exact ⟨⟨c.windows,height,c.bands,c.pos,c.budget.trans lo,c.room⟩,
    ⟨root,hm,⟨b.large,b.pos,b.unit.trans lo,b.stride.trans lo,by omega⟩,a.start,a.gap,
      a.windows,a.short,a.high,a.space,a.unit.trans (Nat.mul_self_le_mul_self lo)⟩⟩

theorem wide_strips (d : I.Placement W Q)
    (cfg : Fixed D R K B₀ h W Q J E g n) (c : Conditions J B h W Q n R)
    (budget : B = B₀ ∨ 32768*B*(Nat.log 2 N + 1) ≤ h)
    (fit : Scale.Fits G B m N h) (large : 10^7 ≤ G) :
    Strips I.u false D R (128*G*h) (d.used false) ∧
    Strips I.u true D R (128*G*h) (d.used true) := by
  apply strips_wide d c cfg.size cfg.gap _ (Nat.mul_le_mul_right h (by omega))
  rcases budget with rfl | big
  · exact Or.inl cfg.big
  have le : I.top ≤ N := by
    have := (outer_depth d).2.trans (outer_span d)
    have := (Nat.mul_le_mul_right _ large).trans fit.lower
    omega
  exact Or.inr ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right le) _)).trans big)

#print axioms wider
#print axioms wide_strips

end Cut.Join.Grid.Width
