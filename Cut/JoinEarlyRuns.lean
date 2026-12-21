import Cut.JoinEarlyGrid

/-!
Select the windows below the anchor band. An outer chain with more
than Q edges starts at both ends. In a chain with two through Q
edges, only the run from the parent is present.
-/

namespace Cut.Join.Grid

open Finset G57

abbrev Leg (m : ℕ) := Fin m × Bool
abbrev Ranks (ι : Type*) := ι × ℕ → ℕ

namespace Initial

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

def outerEdge (i : Fin m) := i ≠ I.cut ∧ I.side (I.kid i) = false

instance decOuter (i : Fin m) : Decidable (I.outerEdge i) := by
  unfold outerEdge
  infer_instance

def firstRuns (Q : ℕ) : Finset (Leg m) := univ.filter (fun z =>
  I.outerEdge z.1 ∧ 2 ≤ L.len z.1 ∧ (z.2 = false ∨ Q < L.len z.1))

def startNode (z : Leg m) := if z.2 then I.kid z.1 else I.parent (I.kid z.1)

def threshold (B m : ℕ) := 32*(B*B)*m

def top := I.origin + threshold B m

def full (W : ℕ) (i : Fin m) (t : ℕ) :=
  W*W < t ∨ 2*W*threshold B m ≤ (2*W+2*t+1)*I.q i

instance decFull (W : ℕ) (i : Fin m) (t : ℕ) : Decidable (I.full W i t) := by
  unfold full
  infer_instance

theorem full_late (W : ℕ) (i : Fin m) : ∃ t, I.full W i t :=
  ⟨W*W+1,Or.inl (Nat.lt_succ_self _)⟩

noncomputable def steps (W : ℕ) (i : Fin m) := Nat.find (I.full_late W i)

noncomputable def firstPath (W Q : ℕ) (z : Leg m) : Run :=
  ⟨if L.len z.1 ≤ Q then L.len z.1-1 else I.steps W z.1,
   I.rank false (I.startNode z), I.rank false (I.kid z.1), decide (L.len z.1 ≤ Q)⟩

theorem mem_first {z : Leg m} : z ∈ I.firstRuns Q ↔
    I.outerEdge z.1 ∧ 2 ≤ L.len z.1 ∧ (z.2 = false ∨ Q < L.len z.1) := by
  simp [firstRuns]

theorem steps_le (W : ℕ) (i : Fin m) : I.steps W i ≤ W*W+1 :=
  Nat.find_min' (I.full_late W i) (Or.inl (Nat.lt_succ_self _))

theorem steps_last (W : ℕ) (i : Fin m) : I.steps W i = W*W+1 ∨
    2*W*threshold B m ≤ (2*W+2*(I.steps W i)+1)*I.q i := by
  have := I.steps_le W i
  exact (show I.full W i (I.steps W i) from Nat.find_spec _).imp_left (fun _ => by omega)

theorem steps_before {W t : ℕ} {i : Fin m} (ht : t < I.steps W i) :
    (2*W+2*t+1)*I.q i < 2*W*threshold B m :=
  Nat.lt_of_not_ge (fun h => Nat.find_min (I.full_late W i) ht (Or.inr h))

variable (a : Parameters p K J B E h g W Q)
include a

theorem positive_unit : 0 < B*B := a.gap.trans_le a.outer_gap

theorem initial_space (i : Fin m) :
    (2*W+1)*I.q i < 2*W*threshold B m := by
  have pos := Nat.mul_pos (positive_unit a) (show 0 < m by have := a.size; omega)
  calc
    _ ≤ (2*W+1)*(11*(B*B)*m) := Nat.mul_le_mul_left _ (I.outerBound a.size _)
    _ = (22*W+11)*(B*B*m) := by ring
    _ < (64*W)*(B*B*m) := Nat.mul_lt_mul_of_pos_right (by have := a.windows; omega) pos
    _ = _ := by unfold threshold; ring

theorem steps_pos (i : Fin m) : 0 < I.steps W i := by
  by_contra hn
  have := I.steps_last W i
  rw [show I.steps W i = 0 by omega] at this
  have := I.initial_space a i
  simp only [Nat.mul_zero,Nat.add_zero] at *
  omega

theorem below_top (x : Principal m) : I.rank false x < I.top := by
  have := I.outerBound a.size x
  have := Nat.mul_pos (positive_unit a) (show 0 < m by have := a.size; omega)
  change I.origin + I.outerCoord x < I.origin + 32*(B*B)*m
  rw [Nat.mul_assoc 32]
  rw [Nat.mul_assoc 11] at *
  omega

theorem unique_bin {i j : Fin m} (hi : I.outerEdge i) (hj : I.outerEdge j)
    (e : I.q i/(B*B) = I.q j/(B*B)) : i = j := by
  apply (children_image I.roots I.selected.toDivision a.root).2
    (mem_erase.mpr ⟨hi.1,mem_univ i⟩) (mem_erase.mpr ⟨hj.1,mem_univ j⟩)
  by_contra hn
  have sep : separated (B*B) (I.q i) (I.q j) :=
    I.spaced.vertices _ _ (hi.2.trans hj.2.symm) hn
  rcases sep with h | h <;> have he := Nat.div_le_div_right (c := B*B) h <;>
    rw [Nat.add_div_right _ (positive_unit a)] at he <;> omega

theorem two_runs (t : ℕ) :
    ((I.firstRuns Q).filter (fun z => I.q z.1/(B*B) = t)).card ≤ 2 := by
  rw [← Fintype.card_bool,← card_univ]
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ _ => mem_univ _
  · intro x hx y hy eq
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact Prod.ext (I.unique_bin a (I.mem_first.mp hx).1 (I.mem_first.mp hy).1
      (hx'.trans hy'.symm)) eq

#print axioms two_runs

end Initial

end Cut.Join.Grid
