import Cut.JoinAnchors
import Cut.WidthGrid

/-!
The hinge estimates apply to the actual ranks chosen in the windows
and the anchor band. Rows are indexed by chains in the forest and by
their children in the sum of widths.
-/

namespace Cut.Join.Grid.Initial

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

def shortRanks (u : Ranks (Leg m)) (i : Fin m) (t : ℕ) :=
  if t = 0 then I.rank false (I.parent (I.kid i))
  else if t < L.len i then u ((i,false),t) else I.rank false (I.kid i)

noncomputable def armRanks (W : ℕ) (u v : Ranks (Leg m)) (z : Leg m) (t : ℕ) :=
  if t = 0 then I.rank false (I.startNode z)
  else if t ≤ I.steps W z.1 then u (z,t) else v (z,1)

noncomputable def chainLoss (W Q : ℕ) (u v : Ranks (Leg m)) (t : ℕ) (i : Fin m) :=
  if L.len i ≤ Q then Width.loss t (I.shortRanks u i) (L.len i)
  else Width.loss t (I.armRanks W u v (i,false)) (I.steps W i+1) +
    Width.loss t (I.armRanks W u v (i,true)) (I.steps W i+1)

def outerSet := univ.filter I.outerEdge

noncomputable def earlyLoss (W Q : ℕ) (u v : Ranks (Leg m)) (t : ℕ) (x : Principal m) :=
  ∑ i ∈ I.outerSet, if I.kid i = x then I.chainLoss W Q u v t i else 0

variable {I} {u v : Ranks (Leg m)}

namespace Anchored

variable (b : I.Anchored W Q u v)
include b

theorem shortPath {i : Fin m} (ho : I.outerEdge i) (le : L.len i ≤ Q) :
    Width.Short I.origin W (I.outerCoord (I.parent (I.kid i))) (I.q i)
      (L.len i-1) (I.shortRanks u i) := by
  constructor
  · rfl
  · have := L.pos i
    rw [Nat.sub_add_cancel this,shortRanks,if_neg (by omega),if_neg (by omega)]
    rfl
  · intro j hj hu
    have hz : (i,false) ∈ I.firstRuns Q := I.mem_first.mpr ⟨ho,show 2 ≤ L.len i by omega,Or.inl rfl⟩
    have hjob : ((i,false),j) ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q) :=
      Run.mem_jobs.mpr ⟨hz,hj,by simpa [firstPath,le] using hu⟩
    have := b.early.window _ hjob
    simpa [Run.win,firstPath,le,shortRanks,show j ≠ 0 by omega,show j < L.len i by omega] using this
  · intro j hj hu
    have hz : (i,false) ∈ I.firstRuns Q := I.mem_first.mpr ⟨ho,show 2 ≤ L.len i by omega,Or.inl rfl⟩
    have := b.early.increasing _ hz le j hj hu
    simpa [shortRanks,show j ≠ 0 by omega,show j < L.len i by omega,
      show j+1 < L.len i by omega] using this.le

variable (a : Parameters p K J B E h g W Q)
include a

theorem armPath {z : Leg m} (ho : I.outerEdge z.1) (hl : Q < L.len z.1) :
    Width.Arm I.origin W (threshold B m) (E*m) (I.outerCoord (I.startNode z)) (I.q z.1)
      (I.steps W z.1) (I.armRanks W u v z) := by
  have hn := I.steps_pos a z.1
  have hz := (Run.mem_jobs.mp (I.last_job a ho hl)).1
  refine ⟨rfl,hn,?_,I.steps_last W z.1,?_,?_⟩
  · intro j hj hu
    have hjob : (z,j) ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q) :=
      Run.mem_jobs.mpr ⟨hz,hj,by simpa [firstPath,Nat.not_le.mpr hl] using hu⟩
    have := b.early.window _ hjob
    simpa [Run.win,firstPath,Nat.not_le.mpr hl,armRanks,show j ≠ 0 by omega,hu] using this
  · rw [armRanks,if_neg (by omega),if_pos le_rfl]
    exact b.early.below _ (I.last_job a ho hl)
  · rw [armRanks,if_neg (by omega),if_neg (by omega)]
    exact b.band z (I.mem_anchors.mpr (Or.inr ⟨ho,hl⟩))

theorem chainControl {i : Fin m} (ho : I.outerEdge i) {t : ℕ} (ht : t ≤ I.top) :
    Width.Controlled W (t-I.origin) (I.outerCoord (I.parent (I.kid i))) (I.q i)
      (I.chainLoss W Q u v t i) := by
  have hp := (Nat.le_add_right _ _).trans (I.childLower ho.1)
  have hw : 0 < W := by have := a.windows; omega
  unfold chainLoss
  split
  · rename_i le
    have h := (b.shortPath ho le).control hp hw t
    rwa [Nat.sub_add_cancel (L.pos i)] at h
  · rename_i hn
    have hl := Nat.lt_of_not_ge hn
    exact (b.armPath a (z := (i,false)) ho hl).control
      (b.armPath a (z := (i,true)) ho hl) hp hw ht

theorem control {t : ℕ} (ht : t ≤ I.top) :
    Width.Control I W (t-I.origin) (I.earlyLoss W Q u v t) := by
  obtain ⟨img,inj⟩ := children_image I.roots I.selected.toDivision a.root
  constructor
  intro x hx
  obtain ⟨hs,hn⟩ := I.mem_children.mp hx
  have mem : x ∈ descend I.parent univ := mem_filter.mpr ⟨mem_univ _,hn⟩
  rw [← img] at mem
  obtain ⟨i,hi,he⟩ := mem_image.mp mem
  change I.kid i = x at he
  subst x
  have ho : I.outerEdge i := ⟨(mem_erase.mp hi).1,hs⟩
  have own : i ∈ I.outerSet := mem_filter.mpr ⟨mem_univ _,ho⟩
  rw [earlyLoss,sum_eq_single_of_mem i own,if_pos rfl]
  · exact b.chainControl a ho ht
  · intro j hj hne
    have hj' := (mem_filter.mp hj).2
    exact if_neg (fun e => hne (inj (mem_erase.mpr ⟨hj'.1,mem_univ _⟩) hi e))

#print axioms shortPath
#print axioms armPath
#print axioms control

end Anchored

end Cut.Join.Grid.Initial
