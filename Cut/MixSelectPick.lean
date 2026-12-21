import Cut.MixSelectLoss

/-!
Run simultaneous selection on the surviving rows. Both the
screening cost and the selection error are measured against the
same external size, so the thresholds precede the finite instance.
-/

namespace Cut.MixSelect
open MixMenu Pick MixMark Finset
open scoped Classical
noncomputable section

universe v r i a j

def Chosen {V R I A : Type*} (P : Rows V R) (p : Menu V I A) (x : I → A) (L : List R) :=
  (∀ e ∈ L, e ∈ P.rows ∧ ∀ v ∈ P.row e, p.ready v x) ∧
  L.Pairwise (fun e f => Disjoint (P.row e) (P.row f))

theorem select (b d k m : ℕ) (B ε : ℝ) (nn : 0 ≤ B) (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ {V : Type v} {R : Type r} {I : Type i} {A : Type a} {J : Type j}
      [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype I]
      (P : Rows V R) (p : Menu V I A) (js : Finset J) (a : J → R → ℝ)
      (ys : Finset ((I → A) → ℝ)),
    P.Narrow b → Bounded d p.test → (∀ v, P.demand v ≤ p.chance v) → P.Light η →
    (∀ j ∈ js, ∀ e ∈ P.rows, |a j e| ≤ B) → Uniform m ys →
    Fintype.card V ≤ n → Fintype.card I ≤ n → js.card + ys.card ≤ n^k →
    ∃ x ∈ (menus p.laws).supp, ∃ L, Chosen P p x L ∧
      (∀ j ∈ js, |(L.map (a j)).sum - P.total (a j)| ≤ ε*n) ∧
      Tracks (menus p.laws) ys (ε*n) x := by
  obtain ⟨η,ηp,n₀,g⟩ := Table.selection.{v,r,i,a,j,max i a}
    b (d*d+1) k (max B m) (ε/2) (nn.trans (le_max_left _ _)) (by positivity)
  let C := ((d:ℝ)*d+1)*B
  have cp : 0 ≤ C := by unfold C; positivity
  let z := min η (ε/2/(C+1))
  have zp : 0 < z := by unfold z; positivity
  refine ⟨z,zp,n₀,?_⟩
  intro n hn V R I A J _ _ _ _ P p js a ys size test fit light costs uni ob nm num
  have sp := P.sparse p size test fit (η := η)
    (fun x y ne => (light x y ne).trans (min_le_left _ _)) ηp.le
  have bound (j) (hj : j ∈ js) : (P.screen p).Test (a j) (max B m) :=
    ⟨fun e he => (costs j hj e (mem_filter.mp he).1).trans (le_max_left _ _),
      nn.trans (le_max_left _ _)⟩
  have changes : Table.Changes p.laws ys id (max B m) := by
    intro i x _ y _ diff f hf
    exact (uni f hf i x y diff).trans (le_max_right _ _)
  obtain ⟨x,hx,y,legal,rows,obs⟩ := g n hn (P.screen p) p.laws p.allow p.test p.chance
    js a ys id sp (P.initial p) (fun v => (P.demand_le p v).trans (fit v))
    bound changes ob nm num
  refine ⟨x,hx,y.2,⟨?_,legal.2.2⟩,?_,?_⟩
  · intro e he
    obtain ⟨inRows,ok,_⟩ := legal.2.1 e he
    exact ⟨(mem_filter.mp inRows).1,fun v hv => (p.allowed v x).mp (ok hv)⟩
  · intro j hj
    have pr : z*C ≤ ε/2 := by
      exact (mul_le_mul_of_nonneg_left (show C ≤ C+1 by linarith) zp.le).trans
        ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
    have cap : Fintype.card V*((d:ℝ)*d+1)*z*B ≤ ε/2*n := by
      rw [show Fintype.card V*((d:ℝ)*d+1)*z*B = z*C*Fintype.card V by unfold C; ring]
      exact mul_le_mul pr (Nat.cast_le.mpr ob) (by positivity) (by positivity)
    apply (abs_sub_le _ ((P.screen p).total (a j)) _).trans
    exact (add_le_add (rows j hj) ((P.cost p test light zp.le nn (costs j hj)).trans cap)).trans_eq
      (by ring)
  intro f hf
  exact (obs f hf).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms select

end
end Cut.MixSelect
