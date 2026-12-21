import G57.SkeletonRoot

/-!
Removing a small set of vertices breaks a rooted tree into small
pieces. We use only the child relation. The integer depth in a Rooting
can have gaps after compression.
-/

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V : Type*}

inductive Below (R : Rooting V) (x : V) : V → Prop
  | self : Below R x x
  | step {v : V} (ne : v ≠ R.root) (prev : Below R x (R.parent v)) : Below R x v

variable {R : Rooting V} {x y z : V}

theorem Below.lower (h : Below R x y) : R.depth x ≤ R.depth y := by
  induction h with
  | self => exact le_rfl
  | step ne _ ih => exact ih.trans (R.fall _ ne).le

theorem Below.up (h : Below R x y) (ne : y ≠ x) : Below R x (R.parent y) := by
  cases h with
  | self => exact (ne rfl).elim
  | step _ prev => exact prev

theorem Below.trans (h : Below R x y) (k : Below R y z) : Below R x z := by
  induction k with
  | self => exact h
  | step ne _ ih => exact .step ne ih

theorem Below.child (h : Below R x y) (ne : y ≠ x) :
    ∃ c, R.parent c = x ∧ c ≠ R.root ∧ Below R c y := by
  induction h with
  | self => exact (ne rfl).elim
  | @step v nv _ ih =>
    by_cases e : R.parent v = x
    · exact ⟨v,e,nv,.self⟩
    obtain ⟨c,hc,nc,p⟩ := ih e
    exact ⟨c,hc,nc,.step nv p⟩

theorem Below.same_parent (h : Below R x z) (k : Below R y z)
    (ex : R.parent x = R.parent y) (nx : x ≠ R.root) (ny : y ≠ R.root) : x = y := by
  induction h with
  | self =>
    by_contra e
    have low := (k.up e).lower
    rw [ex] at low
    exact (R.fall y ny).not_ge low
  | @step v _ prev ih =>
    by_cases e : v = y
    · rw [e,← ex] at prev
      exact ((R.fall x nx).not_ge prev.lower).elim
    exact ih (k.up e)

def Stable (R : Rooting V) (S : Finset V) :=
  ∀ x ∈ S, R.parent x ∈ S

theorem Stable.up {S : Finset V} (h : Stable R S) (k : Below R x y) (a : y ∈ S) : x ∈ S := by
  induction k with
  | self => exact a
  | step _ _ ih => exact ih (h _ a)

noncomputable def branch (R : Rooting V) (S : Finset V) (x : V) :=
  S.filter (Below R x)

theorem mem_branch {S : Finset V} :
    y ∈ branch R S x ↔ y ∈ S ∧ Below R x y := mem_filter

theorem Stable.remove {S : Finset V} (h : Stable R S) (x : V) :
    Stable R (S \ branch R S x) := by
  intro y hy
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨h y a,fun hz => b (mem_branch.mpr ⟨a,?_⟩)⟩
  have p := (mem_branch.mp hz).2
  by_cases e : y = R.root
  · simpa only [e,R.fixed] using p
  exact .step e p

end Cut.Slice
