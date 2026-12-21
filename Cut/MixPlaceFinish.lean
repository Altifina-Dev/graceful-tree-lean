import Cut.MixPlaceTolerance

/-!
A finite mixed instance now has no selection hypothesis. The
data are an opening, regular components, a sufficiently accurate
proposal law and bounds on the contact sites.
-/

namespace Cut.MixPlace
open MixWeight MixClose MixRepair MixMark MixMenu MixOpen Finset
open scoped Classical
noncomputable section

universe v

set_option maxHeartbeats 1500000 in
theorem finish {r d : ℕ} (k Δ H q : ℕ) (ρ : ℝ)
    {c : Rates (MixMark.width r)} {δ : ℝ} (a : Accuracy c d δ) :
    ∃ m : ℕ, 0 < m ∧ ∀ M : ℕ, m ≤ M →
    ∀ {path : Bool} {K : ℤ} {T : MixSupply.Tree.{v}}
      {F : Board T} {A : ℕ → Finset T.V} {y : ℕ → T.V → ℤ}
      {L S X G b u n l D w : ℕ} {zero : Bool} {ξ ε α : ℝ}
      {mobile U V Y : Finset T.V} {f : T.V → T.V}
      (p : Library path M K r) (z : Tuple path → ℝ)
      {P : Plan ↥mobile (Option T.V) T.V (Fin w) path}
      (roster : Roster P T.V T.size H) (R : Finset ↥mobile),
    P.Accurate ε u k ρ → (zero = true → P.Bundled) → P.d.H = M+1 →
    Limited c → P.D = p.measure c z → P.d.p.Plenty α →
    10000*ε ≤ α → 0 ≤ ξ → 48*ξ ≤ α → (c.θ+c.ψ)*(MixMark.width r:ℝ) ≤ ξ →
    (∀ x ∈ R, ∀ j, Edge.contact x j ∉ P.s) → 2*α*P.d.H ≤ (R.card : ℝ) →
    roster.tiny (T.size/m) → MixPlace.Sparse P zero (T.size/m) →
    T.size ≤ q*u → 180000*ε ≤ δ/2 → T.size = M+S+1 → F.Sound X S M →
    MixOpen.Sparse T F.P F.p M G b → Menu T F.P F.p M S L A y →
    Limits M S G L b u d Δ n l 0 c.ψ δ 0 →
    (fixed T F.P F.p M).card ≤ n → Y.card ≤ l →
    (((F.P ∪ mobile)ᶜ).card:ℝ) ≤ δ/2*M →
    Regular F U mobile f path D → Later F path X S Δ d A mobile Y V →
    Model F mobile P M →
    (∀ x y : ↥mobile, f x.val = f y.val → P.L.comp x = P.L.comp y) →
    G57.Graceful T.G := by
  obtain ⟨err,pos,eps,test,frac⟩ := precision a q Δ
  obtain ⟨m,mp,pick⟩ := uniform.{v,v,v,0,v,v} r k d Δ H q err ρ (δ/2) pos (half_pos a.pos) eps
  refine ⟨m,mp,?_⟩
  intro M big path K T F A y L S X G b u n l D w zero ξ ε α mobile U V Y f p z
    P roster R law bun range lim equal many small xp thin freq free plenty off sp cut tiny
    size sound sparse menu bounds fixedSize layer outside regular later model same
  have narrow := bounds.narrow
  have low : M ≤ T.size := by omega
  have high : T.size ≤ 2*M := by omega
  have short : u ≤ M := by have := bounds.cut; omega
  obtain ⟨I,B,s,x,rows,_,good,reach,cert⟩ :=
    pick M big (F := F) p c z roster R law bun range narrow menu sound.2
      lim (reserve_extent a bounds) frac high equal many small xp thin freq free plenty
      off sp low high cut tiny short
  exact MixClose.complete size sound sparse menu a
    (tolerance pos eps test (low.trans cut) bounds) fixedSize layer outside regular later model
    same equal cert good reach

#print axioms finish

end
end Cut.MixPlace
