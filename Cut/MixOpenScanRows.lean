import Cut.MixOpenTwigs

/-!
Assign the two rows of the forest depth diagram. The regular
right positions are increasing and the separate right targets
are distinct and disjoint from them.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H : Finset T.V} {p : T.V → ℤ}
    {L G D t y : ℕ} {z w a b : ℕ → T.V} {E : Finset Scan.Pair} {r : ℕ → ℕ}

noncomputable def forestL (T : Tree) (H : Finset T.V) (p : T.V → ℤ) (X : ℕ) :=
  range X ∪ H.image (slot X p)

def forestR (X : ℕ) (E : Finset Scan.Pair) (r : ℕ → ℕ) :=
  Scan.entries X r ∪ Scan.targets E

structure ScanRows (T : Tree) (H : Finset T.V) (p : T.V → ℤ)
    (L t : ℕ) (z w : ℕ → T.V) (E : Finset Scan.Pair)
    (r : ℕ → ℕ) (a b : ℕ → T.V) : Prop where
  old : ∀ v ∈ H, a (slot (L*t) p v) = v
  even : ∀ x < L*t, a x = evenAt T z L x
  odd : ∀ x < L*t, b (r x) = oddAt T z L x
  twig : ∀ e ∈ E, b e.2 = w e.1

abbrev Scanned (T : Tree) (L G t y : ℕ) (z : ℕ → T.V) (E : Finset Scan.Pair)
    (r : ℕ → ℕ) := Scan.State L G (branches T z L t) (L*t) y E r

theorem Scan.State.inj {X : ℕ} {B : Finset ℕ}
    (s : Scan.State L G B X y E r) : Set.InjOn r (range X) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact ((s.order _ _ l (mem_range.mp hj)).ne e).elim
  · exact l
  exact ((s.order _ _ l (mem_range.mp hi)).ne e.symm).elim

theorem Scan.State.pins {X : ℕ} {B : Finset ℕ}
    (s : Scan.State L G B X y E r) (g : 1 ≤ G) :
    Set.InjOn Prod.snd (E : Set Scan.Pair) := by
  intro i hi j hj e
  by_contra no
  have := s.spaced i hi j hj no
  omega

theorem Sites.grid_inj (h : Sites T L H p) (X : ℕ) : Set.InjOn (slot X p) H := by
  intro x hx y hy e
  have := (h.range _ hx).1
  have := (h.range _ hy).1
  apply h.labels hx hy
  unfold slot at e
  omega

theorem Tracks.rows (c : Tracks T H L G D t z) (s : Scanned T L G t y z E r)
    (h : Sites T L H p) (w : ℕ → T.V) : ∃ a b, ScanRows T H p L t z w E r a b := by
  letI : Nonempty T.V := ⟨T.R.root⟩
  obtain ⟨f,sites⟩ := row_at (h.grid_inj (L*t)) id
  obtain ⟨o,odd⟩ := row_at s.inj (oddAt T z L)
  obtain ⟨u,twig⟩ := row_at (s.pins c.gap) (fun e => w e.1)
  let a (x) := if x < L*t then evenAt T z L x else f x
  let b (y) := if y ∈ Scan.entries (L*t) r then o y else u y
  refine ⟨a,b,?_,fun _ m => if_pos m,?_,?_⟩
  · intro v hv
    have low : ¬ slot (L*t) p v < L*t := by unfold slot; omega
    exact (if_neg low).trans (sites v hv)
  · intro x hx
    have m := mem_range.mpr hx
    exact (if_pos (mem_image_of_mem r m)).trans (odd x m)
  intro e m
  have hit : e.2 ∈ Scan.targets E := mem_image_of_mem _ m
  exact (if_neg (disjoint_right.mp s.fresh hit)).trans (twig e m)

theorem Scan.path_edge {X x j : ℕ} :
    (x,j) ∈ Scan.path L X r ↔
      ∃ i < X, r i = j ∧ (x = i ∨ x = i+1 ∧ (i+1)%L ≠ 0) := by
  rw [Scan.path,mem_biUnion]
  apply exists_congr
  intro i
  rw [mem_range]
  apply and_congr_right
  intro _
  unfold Scan.atLeft
  split
  next h => simp [h,eq_comm,and_comm]
  next h =>
    simp only [mem_insert,mem_singleton,Prod.mk.injEq,and_iff_left h]
    constructor
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨b.symm,.inl a⟩
      exact ⟨b.symm,.inr a⟩
    rintro ⟨e,a|a⟩
    · exact .inl ⟨a,e.symm⟩
    exact .inr ⟨a,e.symm⟩

#print axioms Tracks.rows

end Cut.MixOpen
