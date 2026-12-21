import Cut.MixPlaceBudget

/-!
Select with a single absolute size threshold for fixed accuracy
and supply constants. All site cutoffs and border choices have
disappeared from the hypotheses on the tree.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair MixMark MixMenu Finset
open scoped Classical
noncomputable section

universe v j c w s u

set_option maxHeartbeats 1300000 in
theorem uniform (r k d Δ H q : ℕ) (err ρ δ : ℝ) (pos : 0 < err) (dp : 0 < δ)
    (eps : 4*err*q ≤ δ) :
    ∃ m : ℕ, 0 < m ∧ ∀ M : ℕ, m ≤ M →
    ∀ {path : Bool} {K : ℤ} {V : Type v} {J : Type j} {C : Type c}
      {W : Type w} {Z : Type s}
      [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
      [Fintype C] [DecidableEq C]
      {T : MixSupply.Tree.{u}} {F : MixClose.Board T} {A : ℕ → Finset T.V}
      {y : ℕ → T.V → ℤ} {L E : ℕ}
      (p : Library path M K r) (c : Rates (width r)) (z : Tuple path → ℝ)
      {P : Plan V J C W path} {zero : Bool} {N u : ℕ} {ξ ε α : ℝ}
      (f : Roster P Z N H) (R : Finset V),
    P.Accurate ε u k ρ → (zero = true → P.Bundled) → P.d.H = M+1 →
    10*E ≤ M → MixOpen.Menu T F.P F.p M E L A y → 0 ∈ F.labels →
    Limited c → 1 ≤ fraction r c.θ*M → err ≤ fraction r c.θ →
    Fintype.card C ≤ 2*M → P.D = p.measure c z → P.d.p.Plenty α →
    10000*ε ≤ α → 0 ≤ ξ → 48*ξ ≤ α → (c.θ+c.ψ)*(MixMark.width r:ℝ) ≤ ξ →
    (∀ x ∈ R, ∀ a, Edge.contact x a ∉ P.s) → 2*α*P.d.H ≤ (R.card : ℝ) →
    f.tiny (N/m) → Sparse P zero (N/m) → M ≤ N → N ≤ 2*M → N ≤ q*u →
    180000*ε ≤ δ → u ≤ M →
    ∃ (I : Finset Z) (B : ℕ) (s : Setting P ↥I M B) (x : p.State c) (rows : List (Choice V C W)),
      s.zero = zero ∧ s.sheet.Good s.zero (p.pool.store.marked c x) rows ∧
      P.Reached M u δ rows ∧ p.Certified c A y E d Δ (err*M) x := by
  obtain ⟨a,ha⟩ := exists_nat_gt (12*(k:ℝ)*q/δ)
  have ap : 0 < a := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) ha)
  have scale : 12*(k:ℝ)*q ≤ δ*a := by rw [mul_comm δ,← div_le_iff₀ dp]; exact ha.le
  let B (D : ℕ) := blockWidth a H D
  choose η hη using fun D => placement.{v,j,c,w,s,u} r k d Δ D (B D) err pos
  have hp (D) := (hη D).1
  choose M₀ place using fun D => (hη D).2
  choose b grow big good using fun D => large_enough k (B D+M₀ D) D ρ (hp D)
  obtain ⟨m,cutoff⟩ := finite_cutoff.{s} a b grow
  refine ⟨m+1,by omega,?_⟩
  intro M hm path K V J C W Z _ _ _ _ _ _ _ _ T F A y L E p c z P zero N u ξ ε α
    f R h bun eq short start root lim large errle count law many room xp thin freq free
    plenty off sp low high upper tiny cut
  obtain ⟨D,bm,band⟩ := cutoff f.A f.w N f.positive f.total
  have bpos := (good D).1
  have n : N/(m+1) ≤ N/(b D) := Nat.div_le_div_left (by omega) bpos
  have link : N ≤ b D*(N/b D+1) := by
    have := Nat.mod_add_div N (b D)
    have := Nat.mod_lt N bpos
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have len := big D
  have bp : 0 < B D := Nat.succ_pos _
  have cost := deletion_budget ap pos low upper scale eps band
    (show blockWidth a H D ≤ M from (show B D ≤ M by omega))
  obtain ⟨x,rows,ok,reach,cert⟩ :=
    place D M (by omega) (F := F) p c z f h bun bp eq R short start root lim large errle
      count law many room xp thin freq free plenty
      (fun a ha => (off a ha).trans n) link (fun e a => (sp e a).trans n)
      (pair_budget (hp D) (good D) (by omega) high eq) tiny cut cost
  exact ⟨f.picked D,B D,f.arrange h bun bp eq D (b D),x,rows,rfl,ok,reach,cert⟩

#print axioms uniform

end
end Cut.MixPlace
