import Cut.MixCloseDiscrepancy

/-!
Numerical selection interface to the graceful labeling theorem.
The after-selection assumptions are structural conditions on the
chosen board, missed vertex counts and three coverage comparisons.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixMenu (Rates)
open scoped Classical
noncomputable section

variable {T : Tree} {F B : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
  {path : Bool} {W : Finset (Window T)} {L U V : Finset T.V}
  {X M S G K b u d Δ f l n r : ℕ} {δ ε : ℝ} {k : ℤ}
  {p : MixMark.Library path M k r} {c : Rates (MixMark.width r)}
  {y : p.State c} {t : MixWeight.Tuple path → ℝ}

theorem certified (size : T.size = M+S+1) (s : Sparse T F.P F.p M G b)
    (menu : Menu T F.P F.p M S K A z) (num : (fixed T F.P F.p M).card ≤ f)
    (a : Accuracy c d δ) (q : Limits M S G K b u d Δ f l n c.ψ δ ε)
    (cert : p.Certified c A z S d Δ ε y)
    (h : B.Sound X S M) (pend : Pending B path W) (plan : Plan B path W X S Δ d A L U V)
    (clean : Clean F B (p.pool.store.marked c y))
    (same : ∀ j ≤ S/10, ∀ v ∈ A j, ∀ x ∈ B.P, T.G.Adj v x → x ∈ F.P)
    (marks : anchors B path W ⊆ p.pool.store.marked c y) (layer : L.card ≤ l) (rest : U.card ≤ n)
    (cov : Coverage B path W M u (p.measure c t) δ) : Graceful T.G := by
  let marked := p.pool.store.marked c y
  have legal : Legal path M marked.toList := (p.marked_safe c y).legal
  obtain ⟨total,short,head⟩ := p.monitored c t cert.counts
  rw [Int.toNat_natCast] at head
  have m : 0 < M := by have := q.big; omega
  have linear := p.linear_total c t
  rw [Int.toNat_natCast] at linear
  have miss := cov.total_miss q a.pos
  have enough := a.enough m linear cov.volume miss
  have start := start_lists a menu cert.offers q.lo q.cut q.supply q.err
    (cov.miss _ le_rfl q.le_limit)
  have long := long_lists a cert.long q.err cov.miss
    (cov.block q a.pos h pend clean s legal marks head)
  have low := q.layer_cap clean s legal num layer
  have late_nonneg := mul_nonneg (late_pos Δ c.pos a.pos).le (Nat.cast_nonneg M)
  have layers := middle_lists c.pos (show late Δ c.ψ δ ≤ midLimit Δ c.ψ from min_le_right _ _)
    q.large cert.first q.test (cap := layerCap B M Δ L marked)
    (by linarith only [low,late_nonneg])
  have spent := q.final_cap clean s legal num layer rest miss
  have mid := middle_lists c.pos a.middle q.big cert.middle q.err_bound spent
  have fit := discrepancy_fits h pend marks cov.volume q.err_bound total short
  have res := cert.stock _ (a.allowance miss fit spent)
  refine MixClose.close (e := discrepancy path W.card marked) h pend plan (clean.opening menu same)
    res size q.narrow q.lo q.cut q.small marks (fun _ => enough) start long (fun _ => layers)
    mid ?_ ?_ le_rfl
  · rw [Nat.add_comm W.card,← Nat.sub_le_iff_le_add]
    exact le_max_left _ _
  rw [Nat.add_comm marked.card,← Nat.sub_le_iff_le_add]
  exact le_max_right _ _

#print axioms certified

end
end Cut.MixClose
