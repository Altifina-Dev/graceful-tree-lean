import Cut.MixPlacePairs

/-!
Select from a repaired proposal law. The local hypotheses now
concern its rates, the numbers of contacts and the two scalar
error bounds for the common rescaling.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair MixMark MixMenu Finset
open scoped Classical
noncomputable section

universe v j c w s a u

set_option maxHeartbeats 800000 in
theorem select (r b d Δ D B : ℕ) (Q ε : ℝ) (nn : 0 ≤ Q) (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ {path : Bool} {K : ℤ} {V : Type v} {J : Type j} {C : Type c}
      {W : Type w} {S : Type s} {I : Type a}
      [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
      [Fintype C] [DecidableEq C] [Fintype S]
      {T : MixSupply.Tree.{u}} {F : MixClose.Board T} {A : ℕ → Finset T.V}
      {y : ℕ → T.V → ℤ} {L E : ℕ}
      (p : Library path M K r) (c : Rates (width r)) (z : Tuple path → ℝ)
      {P : Plan V J C W path} (s : Setting P S M B)
      {k n : ℕ} {R : ℤ → Finset V} {ρ ξ β γ : ℝ}
      (js : Finset I) (a : I → Choice V C W → ℝ),
    10*E ≤ M → MixOpen.Menu T F.P F.p M E L A y → 0 ∈ F.labels →
    Limited c → 1 ≤ fraction r c.θ*M → ε ≤ fraction r c.θ →
    Fintype.card C ≤ 2*M → Fintype.card S ≤ D →
    (∀ i, (P.block i).card + (P.arcs i).card + (P.windows i).card + 1 ≤ b) →
    P.Bounded k → P.D = p.measure c z → s.Affordable →
    Rate P.d P.D (Fintype.card W) ρ → s.Exceptions R → (∀ a, (R a).card ≤ n) →
    2*k*P.singleCost ≤ η → P.pairCost ρ k n ≤ η →
    (c.θ+c.ψ)*(width r:ℝ) ≤ ξ → ξ ≤ 1/6 →
    (∑ v, ((s.contacts v).card : ℝ))*β ≤ P.d.H → 0 ≤ β →
    γ ≤ (1-6*ξ)*β → (∀ x, 1 + 8*P.d.p.labelRate (P.L.role x) + P.increase*P.d.H ≤ γ) →
    js.card ≤ 10*M → (∀ j ∈ js, ∀ e ∈ s.sheet.rows, |a j e| ≤ Q) →
    ∃ x : p.State c, ∃ rows : List (Choice V C W),
      s.sheet.Good s.zero (p.pool.store.marked c x) rows ∧
      (∀ j ∈ js, |(rows.map (a j)).sum - s.sheet.table.total (a j)| ≤ ε*M) ∧
      p.Certified c A y E d Δ (ε*M) x := by
  obtain ⟨η,hη,M₀,pick⟩ :=
    LibraryAccess.finite.{c,s,max v w c,a,u} r b d Δ D B Q ε nn pos
  refine ⟨η,hη,M₀,?_⟩
  intro M big path K V J C W S I _ _ _ _ _ _ _ _ _ T F A y L E p c z P s k n R ρ ξ β γ js a
    short start root lim large err count sites bound size eq cheap rate exc per one pair thin low
    room bp slack lab num score
  have cap := s.covered c thin room bp slack lab
  have load := s.sheet.load s.component (s.fits p c z cheap eq (thin.trans low)) s.positive
  obtain ⟨x,rows,ok,near,cert⟩ :=
    pick M big (F := F) p c z s.zero s.site s.positive s.sheet.table js a short start root
      lim large err count sites (s.narrow bound) (s.sheet.clean s.positive)
      (s.light rate size exc per one pair) ⟨_,_,_,_,cap⟩ load num score
  exact ⟨x,rows,s.sheet.unpack ok,near,cert⟩

#print axioms select

end
end Cut.MixPlace
