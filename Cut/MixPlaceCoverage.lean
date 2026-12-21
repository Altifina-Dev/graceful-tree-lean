import Cut.MixPlaceArrange
import Cut.MixWeightCoverage

/-!
The four score families and all mark estimates hold for one
choice of disjoint component proposals. Only the aggregate
weight of sites between the two cutoffs enters the error bound.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair MixMark MixMenu Finset
open scoped Classical
noncomputable section

universe v j c w s u

set_option maxHeartbeats 1300000 in
theorem placement (r k d Δ D B : ℕ) (err : ℝ) (pos : 0 < err) :
    ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ {path : Bool} {K : ℤ} {V : Type v} {J : Type j} {C : Type c}
      {W : Type w} {Z : Type s}
      [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
      [Fintype C] [DecidableEq C]
      {T : MixSupply.Tree.{u}} {F : MixClose.Board T} {A : ℕ → Finset T.V}
      {y : ℕ → T.V → ℤ} {L E : ℕ}
      (p : Library path M K r) (c : Rates (width r)) (z : Tuple path → ℝ)
      {P : Plan V J C W path} {zero : Bool} {N H b n u : ℕ} {ρ ξ ε α δ : ℝ}
      (f : Roster P Z N H) (h : P.Accurate ε u k ρ) (bun : zero = true → P.Bundled)
      (hb : 0 < B) (eq : P.d.H = M+1) (R : Finset V),
    10*E ≤ M → MixOpen.Menu T F.P F.p M E L A y → 0 ∈ F.labels →
    Limited c → 1 ≤ fraction r c.θ*M → err ≤ fraction r c.θ →
    Fintype.card C ≤ 2*M → P.D = p.measure c z → P.d.p.Plenty α →
    10000*ε ≤ α → 0 ≤ ξ → 48*ξ ≤ α → (c.θ+c.ψ)*(MixMark.width r:ℝ) ≤ ξ →
    (∀ x ∈ R, ∀ a, Edge.contact x a ∉ P.s) → 2*α*P.d.H ≤ (R.card : ℝ) →
    f.tiny n → N ≤ b*(n+1) → Sparse P zero n →
    Plan.lightThreshold ρ k n ≤ η*P.d.H →
    180000*ε ≤ δ → u ≤ M →
    k*(((∑ v ∈ f.medium D b, f.w v) : ℕ) + (border M B (Roster.width H D)).card * (2:ℝ))
      + err*M ≤ δ*u/2 →
    ∃ x : p.State c, ∃ rows : List (Choice V C W),
      (f.arrange h bun hb eq D b).sheet.Good zero (p.pool.store.marked c x) rows ∧
      P.Reached M u δ rows ∧ p.Certified c A y E d Δ (err*M) x := by
  obtain ⟨η,hη,M₀,pick⟩ :=
    select.{v,j,c,w,s,max v w c,u} r (3*k+1) d Δ (2*D) B k err (by positivity) pos
  refine ⟨η,hη,M₀+1,?_⟩
  intro M big path K V J C W Z _ _ _ _ _ _ _ _ T F A y L E p c z P zero N H b n u ρ ξ ε α δ
    f h bun hb eq R short start root lim large errle count law many room xp thin freq free
    plenty off cap sp light tiny cut cost
  let s := f.arrange h bun hb eq D b
  have i := h.inputs many room xp thin s.site s.simple R free plenty light
  obtain ⟨x,rows,ok,recorded,cert⟩ := pick M (by omega) (F := F)
    p c z s (P.monitor M) Plan.pay short start root lim large errle count (f.count D)
    i.width i.size law (f.fits h bun hb eq D b) i.rate
    (f.exceptions h bun hb eq D off cap) (exceptional_count sp)
    i.cheap i.joint freq i.low i.room i.pos i.slack i.lab (P.monitor_size (by omega))
    (fun a ha e _ => P.monitor_bound h.size a ha e)
  have marks (a : ℤ) : P.D.mark a ≤ 1 := by
    rw [law,p.anchor_freq]
    exact (prob_bounds _ _).2
  have pay : k*s.loss + err*M ≤ δ*u/2 :=
    (add_le_add (mul_le_mul_of_nonneg_left (f.loss h bun hb eq D b) (Nat.cast_nonneg k))
      le_rfl).trans cost
  exact ⟨x,rows,ok,h.reached eq marks tiny cut (keep := s.keep) (error := err*M) pay recorded,cert⟩

#print axioms placement

end
end Cut.MixPlace
