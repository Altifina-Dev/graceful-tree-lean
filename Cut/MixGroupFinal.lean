import Cut.MixGroupSelect
import Cut.MixGroupCaps
import Cut.MixGroupSizes

/-!
Select the placements together with all marks, without any further
probabilistic hypothesis. The inputs refer only to demands, contact
multiplicities and the scores of individual outcomes.
-/

namespace Cut.MixSelect.LibraryAccess
open MixMark MixMenu MixRepair Finset
open scoped Classical
noncomputable section

universe c s r j u

variable {path : Bool} {M W : ℕ} {S R C : Type*} [Fintype S] [DecidableEq C]
    {u : S → ℤ}

def capacity (C : Type*) {path : Bool} (M : ℕ) (D : MixWeight.Reserve path)
    (zero : Bool) : Object C path M → ℝ :=
  Sum.elim (fun _ => 1) (fun a => supply D zero a.val)

theorem access {r : ℕ} {K : ℤ} (p : Library path M K r)
    (c : Rates (width r)) (z : MixWeight.Tuple path → ℝ)
    (C : Type*) (zero : Bool) (x : Object C path M) :
    capacity C M (p.measure c z) zero x ≤ (book p c C zero).chance x := by
  cases x with
  | inl v => exact (objects p c C zero v).symm.le
  | inr i => exact accessible p c z C zero i

def uses (path : Bool) (C : Type*) (M : ℕ) (u : S → ℤ) (w : 0 < W) :=
  (Group.grid path C M u w).group

def Accepted (path : Bool) (M : ℕ) (zero : Bool) (marked : Finset Asset) :
    Object C path M → Prop := Sum.elim (fun _ => True) (fun a => accept path M zero marked a.val)

def Placement (P : Rows (Object C path M ⊕ Group M W u) R) (w : 0 < W)
    (zero : Bool) (marked : Finset Asset) (L : List R) :=
  (∀ e ∈ L, e ∈ P.rows ∧ ∀ v ∈ P.covered (uses path C M u w) e, Accepted path M zero marked v) ∧
  L.Pairwise (fun e f => Disjoint (P.covered (uses path C M u w) e)
    (P.covered (uses path C M u w) f))

theorem light_same {X Y : Type*} (P : Rows X Y) (η : ℝ)
    (d e : DecidableEq X) : @Rows.Light X Y d P η → @Rows.Light X Y e P η := by
  rw [Subsingleton.elim d e]
  exact id

set_option maxHeartbeats 800000 in
theorem finite (r b d Δ D W : ℕ) (B ε : ℝ) (nn : 0 ≤ B) (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ {path : Bool} {K : ℤ} {C : Type c} {S : Type s} {R : Type r} {J : Type j}
      [Fintype C] [DecidableEq C] [Fintype S]
      {T : MixSupply.Tree.{u}} {F : MixClose.Board T} {A : ℕ → Finset T.V}
      {y : ℕ → T.V → ℤ} {L E : ℕ}
      (p : Library path M K r) (c : Rates (width r)) (z : MixWeight.Tuple path → ℝ)
      (zero : Bool) (u : S → ℤ) (w : 0 < W)
      (P : Rows (Object C path M ⊕ Group M W u) R)
      (js : Finset J) (a : J → R → ℝ),
    10*E ≤ M → MixOpen.Menu T F.P F.p M E L A y → 0 ∈ F.labels →
    Limited c → 1 ≤ fraction r c.θ*M → ε ≤ fraction r c.θ →
    Fintype.card C ≤ 2*M → Fintype.card S ≤ D →
    P.Narrow b → P.Clean (uses path C M u w) → P.Light η →
    (∃ h β γ ξ, Caps c C u P h β γ ξ) →
    (∀ v, P.total (fun e => hit (v ∈ P.covered (uses path C M u w) e)) ≤
      capacity C M (p.measure c z) zero v) →
    js.card ≤ 10*M → (∀ j ∈ js, ∀ e ∈ P.rows, |a j e| ≤ B) →
    ∃ x : p.State c, ∃ rows : List R, Placement P w zero (p.pool.store.marked c x) rows ∧
      (∀ j ∈ js, |(rows.map (a j)).sum - P.total (a j)| ≤ ε*M) ∧
      p.Certified c A y E d Δ (ε*M) x := by
  have large := overhead_large r D
  let H := overhead r D
  have hp : 0 < H := by unfold H; omega
  obtain ⟨η,hη,n₀,g⟩ := on_grid.{c,s,s,0,0,r,j} b (4*influence (width r))
    (25+d+Δ) (Library.stiffness r d Δ) D W B (ε/H) nn (by positivity)
  refine ⟨η,hη,n₀+1,?_⟩
  intro M hm path K C S R J _ _ _ T F A y L E p c z zero u w P js a short start root
    thin big err size sites narrow clean light caps load num costs
  have mp : 1 ≤ M := by omega
  have high : 1000*M ≤ H*M := Nat.mul_le_mul_right M large
  obtain ⟨h,β,γ,ξ,cap⟩ := caps
  obtain ⟨cost,ok⟩ := allocations p c C zero u w P cap
  have count := (Nat.add_le_add_left (p.watch_size c (d := d) (Δ := Δ) A y short) js.card).trans
    (enough_lists mp high num)
  obtain ⟨x,_,rows,ready,sep,scores,track⟩ :=
    g (H*M) (by omega) (Group.grid path C M u w) P (book p c C zero) cost
      js a (p.watch c A y E d Δ) sites narrow (bounded p c C zero) ok clean
      (fun v => (load v).trans (access p c z C zero v))
      (light_same P η _ _ light) costs (p.watch_stable c start root)
      (enough_objects path r D mp size) (enough_draws p c D) count
  have eq : ε/H*(↑(H*M):ℝ) = ε*M := by push_cast; field_simp
  rw [eq] at scores track
  refine ⟨x,rows,⟨?_,sep⟩,scores,p.certificate c start root thin track big
    (mul_le_mul_of_nonneg_right err (by positivity))⟩
  intro e he
  refine ⟨(ready e he).1,?_⟩
  rintro (v|i) h
  · exact trivial
  exact (ready e he).2 _ h

#print axioms finite

end
end Cut.MixSelect.LibraryAccess
