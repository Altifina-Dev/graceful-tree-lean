import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
For a single designation, find many alternatives avoiding a given
set of resources. The row sets here omit the prescribed resources,
which the alternatives are allowed to share.
-/

namespace Cut.Dict
open Finset

variable {S R : Type*} [DecidableEq R]

/-- Number of seeds using a specified resource. Different seeds are
counted separately even if they give the same row. -/
def load (pool : Finset S) (row : S → Finset R) (x : R) :=
  (pool.filter (fun t => x ∈ row t)).card

theorem load_zero {pool : Finset S} {row : S → Finset R} {x : R} :
    load pool row x = 0 ↔ ∀ t ∈ pool, x ∉ row t := by
  simp [load,filter_eq_empty_iff]

theorem load_le (pool : Finset S) (row : S → Finset R) (x : R) :
    load pool row x ≤ pool.card := card_filter_le _ _

theorem load_total {pool : Finset S} {row : S → Finset R} {b : ℕ}
    (h : ∀ t ∈ pool, (row t).card ≤ b) (A : Finset R) :
    ∑ x ∈ A, load pool row x ≤ pool.card*b := by
  simp only [load,card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ pool, b := by
      refine sum_le_sum (fun t ht => ?_)
      rw [← card_filter]
      exact (card_le_card (show A.filter (fun x => x ∈ row t) ⊆ row t from
        fun _ hx => (mem_filter.mp hx).2)).trans (h t ht)
    _ = _ := by simp

variable [DecidableEq S] {pool : Finset S} {row : S → Finset R} {b C L : ℕ}

/-- A forbidden resource rules out at most C seeds. A forbidden seed
rules out just itself. -/
theorem avoid (hit : ∀ x, load pool row x ≤ C) (A : Finset R) (used : Finset S)
    (room : A.card*C+used.card < pool.card) :
    ∃ t ∈ pool, t ∉ used ∧ Disjoint (row t) A := by
  let bad := A.biUnion (fun x => pool.filter (fun t => x ∈ row t))
  have small : bad.card ≤ A.card*C := card_biUnion_le_card_mul _ _ C (fun x _ => hit x)
  have size := (card_union_le bad used).trans_lt
    (lt_of_le_of_lt (Nat.add_le_add_right small _) room)
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card size
  have he := not_or.mp (mt mem_union.mpr hn)
  refine ⟨t,ht,he.2,disjoint_left.mpr ?_⟩
  intro x hx ha
  exact he.1 (mem_biUnion.mpr ⟨x,ha,mem_filter.mpr ⟨ht,hx⟩⟩)

/-- Select L distinct seeds. Their resources are disjoint from the
blocked set and used at most once among the L choices. -/
theorem choose_many (width : ∀ t ∈ pool, (row t).card ≤ b)
    (hit : ∀ x, load pool row x ≤ C) (blocked : Finset R)
    (room : (blocked.card+L*b)*C+L ≤ pool.card) :
    ∃ D : Finset S, D ⊆ pool ∧ D.card = L ∧
      (∀ t ∈ D, Disjoint (row t) blocked) ∧ ∀ x, load D row x ≤ 1 := by
  induction L with
  | zero => exact ⟨∅,by simp [load]⟩
  | succ L ih =>
    rw [Nat.succ_mul,← Nat.add_assoc blocked.card] at room
    have le := Nat.mul_le_mul_right C (Nat.le_add_right (blocked.card+L*b) b)
    obtain ⟨D,sub,sz,clear,one⟩ := ih (by omega)
    have size : (D.biUnion row).card ≤ L*b := by
      rw [← sz]
      exact card_biUnion_le_card_mul _ _ b (fun t ht => width t (sub ht))
    have cap := (card_union_le blocked (D.biUnion row)).trans (Nat.add_le_add_left size _)
    have bound := Nat.mul_le_mul_right C cap
    obtain ⟨t,ht,hnew,hd⟩ := avoid hit (blocked ∪ D.biUnion row) D (by omega)
    refine ⟨insert t D,insert_subset ht sub,by rw [card_insert_of_notMem hnew,sz],?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact disjoint_left.mpr (fun x hx hb => disjoint_left.mp hd hx (mem_union_left _ hb))
      · exact clear _ hu
    · intro x
      by_cases hx : x ∈ row t
      · have no : load D row x = 0 := load_zero.mpr (fun u hu hit =>
          disjoint_left.mp hd hx (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hit⟩)))
        unfold load at no ⊢
        rw [filter_insert,if_pos hx,card_insert_of_notMem,no]
        exact fun h => hnew (mem_filter.mp h).1
      · unfold load
        rw [filter_insert,if_neg hx]
        exact one x

#print axioms choose_many

end Cut.Dict
