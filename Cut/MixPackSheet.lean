import Cut.MixPackExpand

/-!
Expose the demand of every underlying object and every group
directly as a weighted sum over the original component outcomes.
-/

namespace Cut.MixSelect
open MixMark MixMenu MixRepair LibraryAccess Finset
open scoped Classical
noncomputable section

structure Sheet (R C : Type*) {S : Type*} [Fintype S]
    (M W : ℕ) (u : S → ℤ) (path : Bool) where
  rows : Finset R
  order : R → Order C M W u
  cost : R → ℝ
  pos : ∀ e ∈ rows, 0 ≤ cost e
  valid : ∀ e ∈ rows, (order e).Valid path

namespace Sheet

variable {S C R : Type*} [Fintype S] {u : S → ℤ} {M W : ℕ} {path : Bool}
    (p : Sheet R C M W u path) (w : 0 < W)

def mass (f : R → Prop) := ∑ e ∈ p.rows, p.cost e * hit (f e)

theorem mono {f g : R → Prop} (h : ∀ e ∈ p.rows, f e → g e) : p.mass f ≤ p.mass g := by
  apply sum_le_sum
  intro e he
  refine mul_le_mul_of_nonneg_left ?_ (p.pos _ he)
  by_cases a : f e
  · simp [a,h e he a]
  by_cases b : g e <;> simp [a,b]

variable [DecidableEq C]

def table : Rows (Order.Request C path M W u) R where
  rows := p.rows
  row e := (p.order e).pack path
  w := p.cost
  pos := p.pos
  has e _ := ⟨_,((p.order e).mem_component _).mpr rfl⟩

theorem narrow {b : ℕ} (size : ∀ e ∈ p.rows, (p.order e).need.card + 1 ≤ b) :
    p.table.Narrow b := fun e m => ((p.order e).size (p.valid e m)).trans (size e m)

theorem clean : p.table.Clean (uses path C M u w) :=
  fun e m _ a _ b ne => (p.order e).clean w (p.valid e m) a b ne

theorem request (e : R) (he : e ∈ p.rows) (a : Number path M) :
    Sum.inr a ∈ p.table.covered (uses path C M u w) e ↔ a.val ∈ (p.order e).need :=
  (p.order e).expanded w (p.valid e he)

theorem component (e : R) (i : C) :
    Sum.inl i ∈ p.table.covered (uses path C M u w) e ↔ i = (p.order e).component :=
  (p.order e).expanded_id w i

theorem numerical (a : Number path M) :
    p.table.total (fun e => hit (Sum.inr a ∈ p.table.covered (uses path C M u w) e)) =
      p.mass (fun e => a.val ∈ (p.order e).need) :=
  sum_congr rfl fun e m => congrArg (p.cost e * ·) (congrArg hit (propext (p.request w e m a)))

theorem token (i : C) :
    p.table.total (fun e => hit (Sum.inl i ∈ p.table.covered (uses path C M u w) e)) =
      p.mass (fun e => i = (p.order e).component) :=
  sum_congr rfl fun e _ => congrArg (p.cost e * ·) (congrArg hit (propext (p.component w e i)))

theorem paired (g : Group M W u) :
    p.table.demand (.inr g) = p.mass (fun e => g ∈ (p.order e).pairs) := by
  rw [Rows.demand,Rows.through,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : g ∈ (p.order e).pairs <;> simp [table,h]

theorem pair {x y : Order.Request C path M W u} :
    (∑ e ∈ p.table.pair x y, p.table.w e) =
      p.mass (fun e => x ∈ (p.order e).pack path ∧ y ∈ (p.order e).pack path) := by
  rw [Rows.pair,Rows.through,sum_filter,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : x ∈ (p.order e).pack path <;> by_cases k : y ∈ (p.order e).pack path <;>
    simp [table,h,k]

#print axioms numerical
#print axioms pair

end Sheet
end
end Cut.MixSelect
