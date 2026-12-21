import Cut.MixWeightPalette
import Mathlib.Data.Finset.Sort

/-! Traverse in increasing priority. The stored list is reversed,
so the head of a nonempty prefix is the last operation applied. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace State
variable {V W : Type*} [DecidableEq V] {path : Bool} (q : State V W path)

def replace (x : V) (a : ℤ) : State V W path :=
  ⟨q.raw,Function.update q.label x a,insert x q.changed⟩

end State

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def step (q : State V W path) (x : V) : Pick.Law (State V W path) :=
  if P.need q x then (P.fresh q x).map (q.replace x) else Pick.Law.point q

theorem cases_step {q y : State V W path} {x : V} (h : y ∈ (P.step q x).supp) :
    (¬ P.need q x ∧ y = q) ∨
    (P.need q x ∧ ∃ a ∈ P.palette q x, y = q.replace x a) := by
  by_cases b : P.need q x
  · rw [step,if_pos b,Pick.Law.mem_map] at h
    obtain ⟨a,ma,e⟩ := h
    exact Or.inr ⟨b,a,ma,e.symm⟩
  rw [step,if_neg b] at h
  exact Or.inl ⟨b,mem_singleton.mp h⟩

def orderList : List V :=
  letI := LinearOrder.lift' P.rank P.order.inj
  univ.sort (· ≥ ·)

theorem order_sorted : P.orderList.Pairwise (fun x y => P.rank y < P.rank x) := by
  letI := LinearOrder.lift' P.rank P.order.inj
  exact sort_sorted_gt univ

theorem order_all (x : V) : x ∈ P.orderList := by
  letI := LinearOrder.lift' P.rank P.order.inj
  exact (mem_sort _).mpr (mem_univ x)

theorem order_split (x : V) :
    ∃ l t, P.orderList = l ++ x :: t ∧
      (∀ y ∈ l, P.rank x < P.rank y) ∧ (∀ y ∈ t, P.rank y < P.rank x) := by
  obtain ⟨l,t,e⟩ := List.append_of_mem (P.order_all x)
  have h := P.order_sorted
  rw [e,List.pairwise_append,List.pairwise_cons] at h
  exact ⟨l,t,e,fun y hy => h.2.2 _ hy x List.mem_cons_self,h.2.1.1⟩

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def walk : List V → Pick.Law (State V W path)
  | [] => (P.U.proposals P.K).map P.start
  | x :: t => (walk t).bind fun q => P.step q x

def finalState := P.walk P.orderList

def repaired := P.finalState.map P.result

theorem raw_test (l : List V) (f : Proposal V W path → ℝ) :
    (P.walk l).avg (fun q => f q.raw) = (P.U.proposals P.K).avg f := by
  induction l with
  | nil => simp [walk,start]
  | cons x t ih =>
    rw [walk,Pick.Law.avg_bind,← ih]
    apply Pick.Law.avg_congr
    intro q _
    apply Eq.trans _ ((P.step q x).avg_const (f q.raw))
    apply Pick.Law.avg_congr
    intro y hy
    rcases P.cases_step hy with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> rfl

theorem walk_support {l : List V} {q : State V W path} (h : q ∈ (P.walk l).supp) :
    q.raw ∈ (P.U.proposals P.K).supp ∧
    (∀ x ∈ q.changed, x ∈ l ∧ ¬ P.frozen q.raw x) ∧
    ∀ x ∉ q.changed, q.label x = P.U.value P.d.H q.raw x := by
  induction l generalizing q with
  | nil =>
    rw [walk,Pick.Law.mem_map] at h
    obtain ⟨z,hz,rfl⟩ := h
    simp [start,hz]
  | cons x t ih =>
    rw [walk,Pick.Law.mem_bind] at h
    obtain ⟨y,hy,hs⟩ := h
    obtain ⟨a,b,c⟩ := ih hy
    rcases P.cases_step hs with ⟨_,rfl⟩|⟨need,v,_,rfl⟩
    · exact ⟨a,fun z hz => ⟨List.mem_cons_of_mem _ (b z hz).1,(b z hz).2⟩,c⟩
    refine ⟨a,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|m
      · exact ⟨List.mem_cons_self,need.1⟩
      exact ⟨List.mem_cons_of_mem _ (b z m).1,(b z m).2⟩
    intro z hz
    simp only [State.replace,mem_insert,not_or] at hz
    exact (Function.update_of_ne hz.1 _ _).trans (c z hz.2)

#print axioms raw_test
#print axioms walk_support
end Plan

end Cut.MixWeight
