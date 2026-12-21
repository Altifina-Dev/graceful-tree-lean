import Cut.Invariant
import Mathlib.Data.Fintype.Perm

/-!
Count the edge sets on the label interval. Two bijections give the same
edge set precisely when they differ by an automorphism of the tree.
The cut and the labels on vertices of degree different from two may be
specified before taking the image.
-/

namespace Cut.Count

open G57

variable {V : Type*} [Fintype V] (T : SimpleGraph V)

def code (f : Label V) : Set (Sym2 ℕ) :=
  Sym2.map (fun x => (f x).val) '' T.edgeSet

@[simp] theorem code_adj (f : Label V) (x y : V) :
    s((f x).val,(f y).val) ∈ code T f ↔ T.Adj x y := by
  let g : V → ℕ := fun x => (f x).val
  have hg : Function.Injective g := fun _ _ h => f.injective (Fin.ext h)
  change Sym2.map g s(x,y) ∈ Sym2.map g '' T.edgeSet ↔ _
  constructor
  · rintro ⟨w,hw,he⟩
    rw [Sym2.map.injective hg he] at hw
    exact T.mem_edgeSet.mp hw
  · exact fun h => ⟨_,T.mem_edgeSet.mpr h,rfl⟩

theorem same_class (f g : Label V) :
    code T f = code T g ↔ ∃ α : T ≃g T, ∀ x, g (α x) = f x := by
  constructor
  · intro h
    let a := f.trans g.symm
    have e (x : V) : g (a x) = f x := g.apply_symm_apply _
    refine ⟨⟨a,?_⟩,e⟩
    intro x y
    change T.Adj (a x) (a y) ↔ T.Adj x y
    rw [← code_adj T g, ← code_adj T f x y,e,e,h]
  · rintro ⟨a,ha⟩
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      induction w using Sym2.ind with
      | _ x y =>
        change s((f x).val,(f y).val) ∈ code T g
        rw [← ha,← ha,code_adj,a.map_adj_iff]
        exact T.mem_edgeSet.mp hw
    · rintro ⟨w,hw,rfl⟩
      induction w using Sym2.ind with
      | _ x y =>
        obtain ⟨u,rfl⟩ := a.surjective x
        obtain ⟨v,rfl⟩ := a.surjective y
        change s((g (a u)).val,(g (a v)).val) ∈ code T f
        rw [ha,ha,code_adj]
        exact a.map_adj_iff.mp (T.mem_edgeSet.mp hw)

noncomputable def labels (P : Label V → Prop) : Finset (Label V) := by
  classical
  exact Finset.univ.filter fun f => Realizes T f ∧ P f

@[simp] theorem mem_labels {P : Label V → Prop} {f : Label V} :
    f ∈ labels T P ↔ Realizes T f ∧ P f := by
  classical
  simp [labels]

noncomputable def classes (P : Label V → Prop) : Finset (Set (Sym2 ℕ)) := by
  classical
  exact (labels T P).image (code T)

theorem mem_classes {P : Label V → Prop} {s : Set (Sym2 ℕ)} :
    s ∈ classes T P ↔ ∃ f, (Realizes T f ∧ P f) ∧ code T f = s := by
  classical
  simp [classes]

theorem monotone {P Q : Label V → Prop} (h : ∀ f, P f → Q f) :
    (classes T P).card ≤ (classes T Q).card := by
  classical
  apply Finset.card_le_card
  intro s hs
  obtain ⟨f,⟨hf,hp⟩,rfl⟩ := (mem_classes T).mp hs
  exact (mem_classes T).mpr ⟨f,⟨hf,h f hp⟩,rfl⟩

noncomputable def total := (classes T (fun _ => True)).card

variable [DecidableRel T.Adj]

def within (q : ℕ) (f : Label V) : Prop :=
  ∃ j, j+1 < Fintype.card V ∧ misses T f j ≤ q

noncomputable def budget (q : ℕ) := (classes T (within T q)).card

noncomputable def alpha := budget T 0

def fixes (j : ℕ) (g : V → ℕ) (r : ℕ) (f : Label V) : Prop :=
  j+1 < Fintype.card V ∧ misses T f j = r ∧
  ∀ x, T.degree x ≠ 2 → (f x).val = g x

noncomputable def pinned (j : ℕ) (g : V → ℕ) (r : ℕ) :=
  (classes T (fixes T j g r)).card

theorem pinned_le {j r q : ℕ} {g : V → ℕ} (h : r ≤ q) :
    pinned T j g r ≤ budget T q :=
  monotone T fun _ he => ⟨j,he.1,he.2.1.le.trans h⟩

theorem budget_le (q : ℕ) : budget T q ≤ total T :=
  monotone T fun _ _ => trivial

theorem all_edges (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    budget T (Fintype.card V - 1) = total T := by
  classical
  apply le_antisymm (budget_le T _)
  apply monotone T
  intro f _
  refine ⟨0,hn,?_⟩
  rw [← ht.card_edgeFinset]
  exact Finset.card_filter_le _ _

theorem zero_iff (f : Label V) : within T 0 f ↔
    ∃ j, j+1 < Fintype.card V ∧ ∀ x y, T.Adj x y → ¬ ((f x).val ≤ j ↔ (f y).val ≤ j) := by
  classical
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  rw [Nat.le_zero,misses,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  constructor
  · intro h x y he
    exact h (show s(x,y) ∈ T.edgeFinset by simpa using he)
  · intro h e he
    induction e using Sym2.ind with
    | _ x y => exact h x y (by simpa using he)

#print axioms same_class
#print axioms all_edges
#print axioms zero_iff

end Cut.Count
