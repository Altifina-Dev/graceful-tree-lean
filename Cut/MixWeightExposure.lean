import Cut.MixWeightEvents

/-! Exposure at a vertex. The target set may depend on the raw
proposal and all previous choices. Its size bounds the conditional
cost of a fresh hit even after the remaining traversal. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open MixMenu (prob)

variable {V J C W A : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def Known (x : V) {A : Sort*} (f : State V W path → A) :=
  ∀ (q : State V W path) (y : V), P.rank x ≤ P.rank y →
    ∀ a : ℤ, f (q.replace y a) = f q

def Matches (x : V) (F : State V W path → Prop) (q : State V W path) :=
  x ∈ q.changed ∧ F q

def Target (x : V) (F : State V W path → Prop) (s : State V W path → Finset ℤ)
    (q : State V W path) := Matches x F q ∧ q.label x ∈ s q

def cost := 6/(P.d.H : ℝ)

theorem cost_nonneg : 0 ≤ P.cost := by have := P.d.h; unfold cost; positivity

theorem step_bound {x : V} {F : State V W path → Prop} (kf : P.Known x F)
    {s : State V W path → Finset ℤ} (ks : P.Known x s)
    {k : ℕ} (size : ∀ q, (s q).card ≤ k) {q : State V W path} (n : x ∉ q.changed) :
    prob (P.step q x) (Target x F s) ≤ k*P.cost * prob (P.step q x) (Matches x F) := by
  by_cases b : P.need q x
  · rw [step,if_pos b,Event.map,Event.map]
    have eq (a : ℤ) : Matches x F (q.replace x a) ↔ F q := by
      rw [Matches,kf _ _ le_rfl]
      simp [State.replace]
    have m (a : ℤ) : Target x F s (q.replace x a) ↔ F q ∧ a ∈ s q := by
      rw [Target,eq,ks _ _ le_rfl]
      simp [State.replace]
    by_cases h : F q
    · simp only [m,eq,h,true_and,prob,MixMenu.hit_true,Pick.Law.avg_const,mul_one]
      exact (Event.member _ _ (P.fresh_mass q x) P.cost_nonneg).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast size q) P.cost_nonneg)
    simp [m,eq,h,prob]
  simp [step,b,prob,Target,Matches,n]

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem late {x : V} {l : List V} (t : List V) (m : ∀ y ∈ l, P.rank x < P.rank y)
    (F : State V W path → Prop)
    (keep : ∀ q y, P.rank x < P.rank y → ∀ a, F (q.replace y a) = F q) :
    prob (P.walk (l ++ t)) F = prob (P.walk t) F := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.cons_append,walk,Event.bind,← ih (fun z hz => m _ (List.mem_cons_of_mem _ hz))]
    apply Pick.Law.avg_congr
    intro q _
    have b := m _ List.mem_cons_self
    by_cases h : P.need q y
    · simp only [step,if_pos h,prob,Pick.Law.avg_map,keep q y b,Pick.Law.avg_const]
    simp [step,h,prob]

theorem expose {x : V} {F : State V W path → Prop} (kf : P.Known x F)
    {s : State V W path → Finset ℤ} (ks : P.Known x s)
    {k : ℕ} (size : ∀ q, (s q).card ≤ k) :
    prob P.finalState (Target x F s) ≤ k*P.cost * prob P.finalState (Matches x F) := by
  obtain ⟨l,t,e,large,small⟩ := P.order_split x
  have b (q : State V W path) (y : V) (r : P.rank x < P.rank y) (a : ℤ) :
      Matches x F (q.replace y a) = Matches x F q := by
    have ne : x ≠ y := fun h => (ne_of_lt r) (congrArg P.rank h)
    rw [Matches,Matches,kf _ _ r.le]
    simp only [State.replace,mem_insert,ne,false_or]
  have c (q : State V W path) (y : V) (r : P.rank x < P.rank y) (a : ℤ) :
      Target x F s (q.replace y a) = Target x F s q := by
    have ne : x ≠ y := fun h => (ne_of_lt r) (congrArg P.rank h)
    rw [Target,Target,b _ _ r,ks _ _ r.le]
    simp only [State.replace,Function.update_of_ne ne]
  rw [finalState,e,P.late _ large _ c,P.late _ large _ b,walk,
    Event.bind,Event.bind,← Pick.Law.avg_const_mul]
  apply Pick.Law.avg_mono
  intro q hq
  exact P.step_bound kf ks size (fun h => (lt_irrefl _) (small x ((P.walk_support hq).2.1 _ h).1))

#print axioms expose
end Plan

end Cut.MixWeight
