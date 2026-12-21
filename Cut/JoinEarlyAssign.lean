import Cut.JoinEarlyRuns

/-!
The selected skeleton fixes the initial runs. Place all these runs
at once and keep a list of their positions and sums for the anchors.
-/

namespace Cut.Join.Grid.Initial

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

theorem firstProps {z : Leg m} (hz : z ∈ I.firstRuns Q) :
    I.side (I.startNode z) = false ∧ I.outerCoord (I.startNode z) ≤ I.q z.1 := by
  obtain ⟨⟨hn,hs⟩,_⟩ := I.mem_first.mp hz
  have := I.childLower hn
  unfold startNode
  split
  · exact ⟨hs,le_rfl⟩
  · exact ⟨(I.roots.same _).trans hs,by omega⟩

variable (a : Parameters p K J B E h g W Q)
include a

theorem firstStarts : Run.Starts (I.firstRuns Q) (I.firstPath W Q)
    (I.reserved false) I.top 0 g := by
  constructor
  · intro z hz
    have := (I.mem_first.mp hz).2.1
    have := I.steps_pos a z.1
    unfold firstPath
    dsimp only
    split <;> omega
  · intro z hz
    exact ⟨I.reserved_mem (I.firstProps hz).1,I.below_top a _⟩
  · intro z hz _
    exact ⟨I.reserved_mem (I.mem_first.mp hz).1.2,I.below_top a _⟩
  · intro z hz hj _
    have hl : L.len z.1 ≤ Q := of_decide_eq_true hj
    have e := I.mem_first.mp hz
    have ef : z.2 = false := e.2.2.resolve_right (by omega)
    have := I.childLower e.1.1
    have := a.outer_gap
    left
    change I.origin + I.outerCoord (I.startNode z) + g ≤ I.origin + I.q z.1
    simp only [startNode,ef,Bool.false_eq_true,if_false]
    omega

theorem firstWindows : Run.Early (I.firstRuns Q) (I.firstPath W Q) (I.reserved false)
    (fun z => I.q z.1) I.origin I.top 0 (B*B) W Q g := by
  refine ⟨I.firstStarts a,a.unit,positive_unit a,a.outer_gap,by have := a.windows; omega,
    ?_,?_,?_,?_,?_,I.two_runs a,I.reserved_order false,I.lower_reserved false⟩
  · intro z hz
    exact (Nat.le_add_left _ _).trans (I.childLower (I.mem_first.mp hz).1.1)
  · intro z _
    have := I.steps_le W z.1
    have := a.enough
    simp only [firstPath]
    split <;> omega
  · intro z _ h'
    simp [firstPath] at h'
    simp only [firstPath,if_neg (Nat.not_le.mpr h')]
    exact I.steps_le W _
  · intro z hz
    exact Nat.add_le_add_left (I.firstProps hz).2 _
  · exact fun _ _ _ => le_rfl

structure Begun (W Q : ℕ) (r : Ranks (Leg m)) : Prop where
  positioned : Run.Positioned (I.firstRuns Q) (I.firstPath W Q) (I.reserved false) g r
  window : ∀ x ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q),
    I.origin ≤ r x ∧ inWindow W (I.q x.1.1) (Run.win (I.firstPath W Q) x) (r x-I.origin)
  below : ∀ x ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q), r x < I.top
  increasing : ∀ z ∈ I.firstRuns Q, L.len z.1 ≤ Q →
    ∀ t, 1 ≤ t → t < L.len z.1-1 → r (z,t) < r (z,t+1)

theorem begin_paths : ∃ r, I.Begun W Q r := by
  obtain ⟨r,hp,hw,hi⟩ := (I.firstWindows a).assign
  refine ⟨r,hp,hw,?_,?_⟩
  · intro x hx
    have hu := (hw x hx).2.2
    have h₁ : Run.win (I.firstPath W Q) x < I.steps W x.1.1 := by
      obtain ⟨_,hl,ht⟩ := Run.mem_jobs.mp hx
      have := I.steps_pos a x.1.1
      by_cases he : L.len x.1.1 ≤ Q
      · simpa [Run.win,firstPath,he] using this
      · simp [Run.win,firstPath,he] at ht ⊢
        omega
    have := Nat.lt_of_mul_lt_mul_left (hu.trans (I.steps_before h₁))
    unfold top
    omega
  · intro z hz h'
    have h₁ := hi z hz (decide_eq_true h')
    simpa [firstPath,h'] using h₁

#print axioms firstWindows
#print axioms begin_paths

end Cut.Join.Grid.Initial
