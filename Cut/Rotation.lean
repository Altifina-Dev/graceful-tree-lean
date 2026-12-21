import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Int.Basic

/-! Section 3. One column can be changed without affecting the multisets in
any other column. We include all oriented edges, so restricting to a triangle
or reversing an orientation requires no additional calculation. -/

namespace Cut.Rotation

open List

inductive Point where
  | p | q | r | t
  deriving DecidableEq, Repr

open Point
abbrev Pot := Point → ℤ

def col (a b : Point) (f : Pot) := f a - f b

structure Line where
  x : ℤ
  y : ℤ
  before : ℤ

namespace Line

def afterStep (l : Line) := l.before + l.y - l.x

def first (l : Line) : Pot
  | p => 0
  | q => -l.x
  | r => -l.before
  | t => l.afterStep

def second (l : Line) : Pot
  | p => l.y - l.x
  | a => l.first a

@[simp] theorem target_first (l : Line) : col p q l.first = l.x := by
  simp [col,first]

@[simp] theorem target_second (l : Line) : col p q l.second = l.y := by
  simp [col,second,first]

theorem other (ls : List Line) (cycle : (ls.map before).Perm (ls.map afterStep))
    (a b : Point) (h : ¬ (a = p ∧ b = q) ∧ ¬ (a = q ∧ b = p)) :
    ((ls.map first).map (col a b)).Perm ((ls.map second).map (col a b)) := by
  have neg := cycle.map (fun x => -x)
  have changeR (l : Line) : col p r l.second = l.afterStep := by
    simp [col,second,first,afterStep]; omega
  have changeT (l : Line) : col p t l.second = -l.before := by
    simp [col,second,first,afterStep]; omega
  have revR (l : Line) : col r p l.second = -l.afterStep := by
    simp [col,second,first,afterStep]; omega
  have revT (l : Line) : col t p l.second = l.before := by
    simp [col,second,first,afterStep]; omega
  cases a <;> cases b <;> try contradiction
  all_goals simp only [map_map,Function.comp_def, changeR,changeT,revR,revT] at *
  all_goals first
    | exact Perm.refl _
    | simp [col,first,second] at * <;> first
      | exact cycle
      | exact cycle.symm
      | exact neg
      | exact neg.symm

/-- Process paired lists from left to right, carrying the running difference. -/
def scan (c : ℤ) : List ℤ → List ℤ → List Line
  | x :: xs, y :: ys => ⟨x,y,c⟩ :: scan (c+y-x) xs ys
  | _, _ => []

theorem scan_spec (c : ℤ) {xs ys : List ℤ} (h : xs.length = ys.length) :
    (scan c xs ys).map x = xs ∧ (scan c xs ys).map y = ys ∧
    c :: (scan c xs ys).map afterStep =
      (scan c xs ys).map before ++ [c + ys.sum - xs.sum] := by
  induction xs generalizing c ys with
  | nil => cases ys <;> simp_all [scan]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      obtain ⟨hx,hy,hc⟩ := ih (c+b-a) (ys := ys) (by simpa using h)
      simp only [scan, map_cons, hx, hy, sum_cons, cons_append]
      exact ⟨True.intro,True.intro,congrArg (c :: ·) (hc.trans (by
        rw [show c+b-a + ys.sum - xs.sum = c + (b + ys.sum) - (a + xs.sum) by omega]))⟩

end Line

/-- The algebraic exchange works for any common sum and any starting carry.
The fresh-port conditions in the manuscript are a separate constraint. -/
theorem swap_column {xs ys : List ℤ} (h : xs.length = ys.length) (hs : xs.sum = ys.sum)
    (c : ℤ) :
    ∃ A B : List Pot, A.map (col p q) = xs ∧ B.map (col p q) = ys ∧
      ∀ a b, (¬ (a = p ∧ b = q) ∧ ¬ (a = q ∧ b = p)) →
        (A.map (col a b)).Perm (B.map (col a b)) := by
  let ls := Line.scan c xs ys
  obtain ⟨hx,hy,hc⟩ := Line.scan_spec c h
  have cycle : (ls.map Line.before).Perm (ls.map Line.afterStep) := by
    rw [show c + ys.sum - xs.sum = c by omega] at hc
    have hperm : (c :: ls.map Line.before).Perm (ls.map Line.before ++ [c]) :=
      perm_append_comm (l₁ := [c]) (l₂ := ls.map Line.before)
    exact Perm.cons_inv (hperm.trans (Perm.of_eq hc.symm))
  exact ⟨ls.map Line.first,ls.map Line.second,
    by simpa [ls,Function.comp_def] using hx, by simpa [ls,Function.comp_def] using hy,
    Line.other ls cycle⟩

end Cut.Rotation

#print axioms Cut.Rotation.swap_column
