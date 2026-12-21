import Cut.PickDraw
import Cut.PickCompose

/-!
A row is accepted precisely when all its objects are still free.
We track the set left over and the list of accepted proposals.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] (P : Table V R)

abbrev State (V R : Type*) := Finset V × List R

def takeRow (s : State V R) (e : R) : State V R :=
  if P.row e ⊆ s.1 then (s.1 \ P.row e,e :: s.2) else s

def act (s : State V R) : Option R → State V R
  | none => s
  | some e => P.takeRow s e

def step (p : Law (Option R)) (s : State V R) := p.map (P.act s)

def Legal (A : Finset V) (s : State V R) : Prop :=
  s.1 ⊆ A ∧ (∀ e ∈ s.2, e ∈ P.rows ∧ P.row e ⊆ A ∧ Disjoint s.1 (P.row e)) ∧
  s.2.Pairwise (fun e f => Disjoint (P.row e) (P.row f))

omit [DecidableEq V] in
theorem start (A : Finset V) : P.Legal A (A,[]) := by simp [Legal]

variable {P} {s : State V R} {A : Finset V} {e : R}

theorem Legal.accept (l : P.Legal A s) (h : e ∈ P.rows) :
    P.Legal A (P.takeRow s e) := by
  rw [takeRow]
  split
  · next free =>
      refine ⟨sdiff_subset.trans l.1,?_,List.pairwise_cons.mpr ⟨?_,l.2.2⟩⟩
      · intro f hf
        rcases List.mem_cons.mp hf with he|hf
        · subst f
          exact ⟨h,free.trans l.1,sdiff_disjoint⟩
        obtain ⟨h₁,h₂,h₃⟩ := l.2.1 f hf
        exact ⟨h₁,h₂,h₃.mono_left sdiff_subset⟩
      · exact fun f hf => (l.2.1 f hf).2.2.mono_left free
  exact l

variable {m : ℕ} {p : Law (Option R)} {r : R → ℝ}

theorem Legal.step (l : P.Legal A s) (h : P.Draw r m p)
    {s' : State V R} (a : s' ∈ (P.step p s).supp) : P.Legal A s' := by
  obtain ⟨o,ho,rfl⟩ := (Law.mem_map _).mp a
  cases o with
  | none => exact l
  | some e => exact l.accept (h.allowed e ho)

theorem Draw.transition (h : P.Draw r m p) (s : State V R) (f : State V R → ℝ) :
    m*((P.step p s).avg f - f s) =
      ∑ e ∈ P.rows, r e * (f (P.takeRow s e) - f s) := by
  rw [step,Law.avg_map]
  exact h.calc_avg (fun o => f (P.act s o))

def alive (S : Finset V) (s : State V R) : ℝ := if S ⊆ s.1 then 1 else 0

def score (a : R → ℝ) (s : State V R) := (s.2.map a).sum

theorem gain (a : R → ℝ) (P : Table V R) (s : State V R) (e : R) :
    score a (P.takeRow s e) - score a s = a e * alive (P.row e) s := by
  by_cases h : P.row e ⊆ s.1 <;> simp [takeRow,score,alive,h]

end
end Cut.Pick.Table
