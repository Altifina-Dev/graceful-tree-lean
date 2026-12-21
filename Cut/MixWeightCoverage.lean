import Cut.MixWeightMonitor

/-! Feed the four recorded counts to the closing argument. For
all j from u through M-floor(4M/5), the prefix estimate is
relative to j, including the additive selection error. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

structure Reached (M u : ℕ) (δ : ℝ) (rows : List (Σ _ : C, Result V W)) : Prop where
  order : (Fintype.card V : ℝ) ≤ counted rows P.orderScore + δ*M
  volume : P.D.total ≤ counted rows P.volumeScore + δ*M
  high : ∀ j, u ≤ j → j ≤ M-4*M/5 →
    (j : ℝ) ≤ counted rows (P.highScore j) + δ*j
  parent : ∀ j, u ≤ j → j ≤ M-4*M/5 →
    honestMarks P.D (fun x => path = false ∧ x < j) ≤ counted rows (P.parentScore j) + δ*j

theorem monitor_all (M : ℕ) :
    P.orderScore ∈ P.monitor M ∧ P.volumeScore ∈ P.monitor M ∧
    ∀ j ≤ M, P.highScore j ∈ P.monitor M ∧ P.parentScore j ∈ P.monitor M := by
  refine ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),?_⟩
  intro j hj
  exact ⟨mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega))))),
    mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (by omega)))))⟩

variable {P} {u k M : ℕ} {ε c δ error : ℝ} {keep : C → Result V W → Prop}
    {rows : List (Σ _ : C, Result V W)}
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem Accurate.reached (h : P.Accurate ε u k c) (size : P.d.H = M+1)
    (marks : ∀ a, P.D.mark a ≤ 1) (tiny : 180000*ε ≤ δ)
    (cut : u ≤ M) (cost : k*P.deleted keep + error ≤ δ*u/2)
    (r : P.Recorded M keep (retain ε) error rows) :
    P.Reached M u δ rows := by
  have pos : 0 ≤ δ := by linarith only [tiny,h.pos]
  have aux {x y a b : ℝ} {j : ℕ} (hj : u ≤ j) (ha : b ≤ 4*j)
      (f : x ≤ a + k*P.deleted keep + 21000*(ε*b))
      (g : a ≤ y + error) : x ≤ y + δ*j := by
    have d := mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg j)
    have m := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) pos
    linarith only [cost,d,m,mul_le_mul_of_nonneg_left ha h.pos.le,f,g,
      mul_nonneg h.pos.le (Nat.cast_nonneg j)]
  have t := P.K.enough
  have f := P.fixed.short
  have big : (P.d.H : ℝ) ≤ 2*M := by
    exact_mod_cast (show P.d.H ≤ 2*(M : ℤ) by omega)
  refine ⟨aux cut (b := Fintype.card V) (by linarith only [h.toPrecision.order,big])
      (h.order_kept keep) (r.read (P.monitor_all M).1),
    aux cut (b := P.d.H) (by linarith only [big,Nat.cast_nonneg (α := ℝ) M])
      (h.volume_kept keep marks) (r.read (P.monitor_all M).2.1),?_,?_⟩
  · intro j a v
    have hi : 4*(P.d.H-1) < 5*(P.d.H-j) := by omega
    apply aux a (b := j) (by linarith only [Nat.cast_nonneg (α := ℝ) j]) (h.high_kept keep a hi)
    exact r.read ((P.monitor_all M).2.2 j (by omega)).1
  intro j a v
  apply aux a (b := j) (by linarith only [Nat.cast_nonneg (α := ℝ) j]) (h.parent_kept keep marks a)
  exact r.read ((P.monitor_all M).2.2 j (by omega)).2

#print axioms Accurate.reached
end Plan

end Cut.MixWeight
