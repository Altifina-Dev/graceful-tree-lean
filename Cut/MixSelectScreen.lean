import Cut.PickFinal
import Cut.MixMenuLocal
import Cut.MixMarkLists

/-!
The proposals before the last deletion. Two objects are neighbors
if they share an inspected coordinate. Throw away just the rows
containing a neighboring pair of distinct objects.
-/

namespace Cut.MixSelect
open MixMenu Pick Finset
open scoped Classical
noncomputable section

structure Rows (V R : Type*) where
  rows : Finset R
  row : R → Finset V
  w : R → ℝ
  pos : ∀ e ∈ rows, 0 ≤ w e
  has : ∀ e ∈ rows, (row e).Nonempty

structure Menu (V I A : Type*) where
  laws : I → Law A
  ready : V → (I → A) → Prop
  test : V → Finset I
  uses : ∀ v, Uses (test v) (ready v)

variable {V R I A : Type*}

namespace Menu

variable [Fintype V] [DecidableEq V] (p : Menu V I A)

def near (v : V) := insert v ((p.test v).biUnion (back p.test))

theorem mem {x y : V} : y ∈ p.near x ↔ y = x ∨ ∃ i ∈ p.test x, i ∈ p.test y := by
  simp [near]

theorem symm (x y : V) (m : x ∈ p.near y) : y ∈ p.near x := by
  rw [mem] at m ⊢
  rcases m with rfl|⟨i,u,v⟩
  · exact .inl rfl
  exact .inr ⟨i,v,u⟩

theorem radius {d : ℕ} (h : Bounded d p.test) (x : V) :
    (p.near x).card ≤ d*d+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right ((h.compose h.rev).size x) 1)

def allow (x : I → A) := univ.filter (fun v => p.ready v x)

omit [DecidableEq V] in
@[simp] theorem allowed (v : V) (x : I → A) : v ∈ p.allow x ↔ p.ready v x := by
  simp [allow]

variable [Fintype I] [DecidableEq I]

def chance (v : V) := prob (menus p.laws) (p.ready v)

end Menu

namespace Rows

variable [DecidableEq V] (P : Rows V R)

def through (x : V) := P.rows.filter (fun e => x ∈ P.row e)

def demand (x : V) := ∑ e ∈ P.through x, P.w e

def pair (x y : V) := (P.through x).filter (fun e => y ∈ P.row e)

def Light (η : ℝ) := ∀ x y, y ≠ x → ∑ e ∈ P.pair x y, P.w e ≤ η

def Narrow (b : ℕ) := ∀ e ∈ P.rows, (P.row e).card ≤ b

def total (a : R → ℝ) := ∑ e ∈ P.rows, P.w e * a e

variable [Fintype V] (p : Menu V I A)

def clear (e : R) := ∀ x ∈ P.row e, ∀ y ∈ P.row e, y ∈ p.near x → y = x

def screen : Table V R where
  rows := P.rows.filter (P.clear p)
  row := P.row
  w := P.w
  near := p.near
  self _ := p.mem.mpr (.inl rfl)
  symm := p.symm
  nonneg e he := P.pos e (mem_filter.mp he).1
  nonempty e he := P.has e (mem_filter.mp he).1
  separate _ he := (mem_filter.mp he).2

theorem through_sub (v : V) : (P.screen p).through v ⊆ P.through v :=
  fun _ m => mem_filter.mpr ⟨(mem_filter.mp (Table.mem_through.mp m).1).1,
    (Table.mem_through.mp m).2⟩

theorem demand_le (v : V) : (P.screen p).demand v ≤ P.demand v :=
  sum_le_sum_of_subset_of_nonneg (P.through_sub p v)
    (fun e he _ => P.pos e (mem_filter.mp he).1)

variable [Fintype I] [DecidableEq I]

theorem initial : (P.screen p).Initial p.laws p.allow p.test p.chance := by
  constructor
  · intro v x _ y _ g
    simp only [Menu.allowed]
    exact p.uses v x y g
  · intro x y g
    exact disjoint_left.mpr fun i hi hj => g (p.mem.mpr (.inr ⟨i,hi,hj⟩))
  intro v
  apply Law.avg_congr
  intro x _
  by_cases a : p.ready v x <;> simp [a]

theorem sparse {η : ℝ} {b d : ℕ} (size : P.Narrow b) (test : Bounded d p.test)
    (fit : ∀ v, P.demand v ≤ p.chance v) (light : P.Light η) (pos : 0 ≤ η) :
    (P.screen p).Sparse b (d*d+1) η := by
  refine ⟨fun e he => size e (mem_filter.mp he).1,p.radius test,?_,?_,pos⟩
  · intro x
    refine ⟨sum_nonneg fun e h => (P.screen p).nonneg e (Table.mem_through.mp h).1,?_⟩
    exact (P.demand_le p x).trans ((fit x).trans (prob_bounds _ _).2)
  intro x y ne
  refine le_trans ?_ (light x y ne)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun e m _ =>
    P.pos e (mem_filter.mp (mem_filter.mp m).1).1)
  exact fun e m => mem_filter.mpr ⟨P.through_sub p x (mem_filter.mp m).1,(mem_filter.mp m).2⟩

#print axioms initial
#print axioms sparse

end Rows
end
end Cut.MixSelect
