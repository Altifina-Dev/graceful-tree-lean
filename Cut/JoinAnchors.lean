import Cut.JoinAnchorLists

/-!
The anchor band receives two ends of each outer chain of length
above Q and the unique incidence at the outer root.
-/

namespace Cut.Join.Grid.Initial

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

def rootAt (s : Bool) := if I.side (some I.cut) = s then some I.cut else p I.cut

theorem root_side (s : Bool) : I.side (I.rootAt s) = s := by
  unfold rootAt
  have ne := I.selected.separated
  split
  · assumption
  · rename_i hn
    cases s <;> cases ha : I.side (some I.cut) <;> cases hb : I.side (p I.cut) <;>
      simp [ha,hb] at ne hn ⊢

theorem root_fixed (s : Bool) : I.parent (I.rootAt s) = I.rootAt s := by
  rw [I.roots.roots]
  unfold rootAt
  split <;> simp

def anchors (Q : ℕ) : Finset (Leg m) := univ.filter (fun z =>
  z = (I.cut,false) ∨ (I.outerEdge z.1 ∧ Q < L.len z.1))

theorem mem_anchors {z : Leg m} : z ∈ I.anchors Q ↔
    z = (I.cut,false) ∨ (I.outerEdge z.1 ∧ Q < L.len z.1) := by
  simp [anchors]

noncomputable def afterEarly (W Q : ℕ) (u : Ranks (Leg m)) :=
  Run.updated (I.firstRuns Q) (I.firstPath W Q) (I.reserved false) u

noncomputable def anchorRun (W : ℕ) (u : Ranks (Leg m)) (z : Leg m) : Run :=
  ⟨1, if z.1 = I.cut then I.rank false (I.rootAt false) else u (z,I.steps W z.1),0,false⟩

noncomputable def afterAnchor (W Q : ℕ) (u v : Ranks (Leg m)) :=
  Run.updated (I.anchors Q) (I.anchorRun W u) (I.afterEarly W Q u) v

structure Anchored (W Q : ℕ) (u v : Ranks (Leg m)) : Prop where
  early : I.Begun W Q u
  placed : Run.Positioned (I.anchors Q) (I.anchorRun W u) (I.afterEarly W Q u) g v
  band : ∀ z ∈ I.anchors Q, I.top ≤ v (z,1) ∧ v (z,1) < I.top + E*m

variable (a : Parameters p K J B E h g W Q) {u v : Ranks (Leg m)}
include a

theorem last_job {z : Leg m} (ho : I.outerEdge z.1) (hl : Q < L.len z.1) :
    (z,I.steps W z.1) ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q) := by
  have := a.enough
  have size : 2 ≤ L.len z.1 := by omega
  refine Run.mem_jobs.mpr ⟨I.mem_first.mpr ⟨ho,size,Or.inr hl⟩,I.steps_pos a z.1,?_⟩
  simp [firstPath,Nat.not_le.mpr hl]

theorem spare : E*m ≤ I.top := by
  have hb := a.bands.unit
  have hj := a.bands.large
  have := Nat.le_mul_of_pos_left E (show 0 < 2000000*J by omega)
  have := a.bands.pos
  have he : E ≤ B*B := (show E ≤ B by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  unfold top threshold
  exact (Nat.mul_le_mul_right _ (he.trans (Nat.le_mul_of_pos_left _ (by decide)))).trans
    (Nat.le_add_left _ _)

theorem starts_anchor (pre : I.Begun W Q u) :
    Run.Starts (I.anchors Q) (I.anchorRun W u) (I.afterEarly W Q u) (I.top-E*m) (E*m) g := by
  refine ⟨fun _ _ => by exact Nat.zero_lt_one,?_,by simp [anchorRun],by simp [anchorRun]⟩
  intro z hz
  rw [Nat.sub_add_cancel (I.spare a)]
  rcases I.mem_anchors.mp hz with rfl | ⟨ho,hl⟩
  · simp only [anchorRun,if_true]
    exact ⟨List.mem_append_left _ (I.reserved_mem (I.root_side false)),I.below_top a _⟩
  · have job := I.last_job a ho hl
    simp only [anchorRun,if_neg ho.1]
    exact ⟨Run.mem_updated job,pre.below _ job⟩

theorem early_length (u : Ranks (Leg m)) (b : Bool) :
    (I.afterEarly W Q u b).length ≤ 5*(Q+2)*m := by
  have ht := Run.updated_length (I.firstWindows a).width (I.reserved false) u b
  have hn := Nat.mul_le_mul_left (Q+1) (leg_count (I.firstRuns Q))
  have hs := I.reserved_length false b
  unfold afterEarly
  linarith only [ht,hn,hs,a.size,Nat.zero_le (Q*m)]

theorem anchor_length (u v : Ranks (Leg m)) (b : Bool) :
    (I.afterAnchor W Q u v b).length ≤ 10*(Q+2)*m := by
  have ht := Run.updated_length (Q := 1) (A := I.anchors Q) (f := I.anchorRun W u)
    (fun _ _ => le_rfl) (I.afterEarly W Q u) v b
  unfold afterAnchor
  linarith only [ht,leg_count (I.anchors Q),I.early_length a u b,Nat.zero_le (Q*m),Nat.zero_le m]

theorem place_anchors : ∃ u v, I.Anchored W Q u v := by
  obtain ⟨u,pre⟩ := I.begin_paths a
  have maxSize (b) : (I.afterEarly W Q u b).length ≤ 10*(Q+2)*m :=
    (I.early_length a u b).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have cap := (leg_count (I.anchors Q)).trans (show 2*m ≤ 10*m by omega)
  obtain ⟨v,hv,loc⟩ := (I.starts_anchor a pre).assign (K := 1) (by decide) a.band_gap
    (a.band_room (maxSize false) (maxSize true) cap a.start)
  refine ⟨u,v,pre,hv,?_⟩
  intro z hz
  have h₁ := loc (z,1) (Run.mem_jobs.mpr ⟨hz,le_rfl,le_rfl⟩)
  simp only [Run.index,anchorRun,Run.band,Bool.false_eq_true,if_false,Nat.mul_one,
    Nat.one_mul,Nat.add_mul] at h₁
  have := I.spare a
  omega

#print axioms place_anchors

end Cut.Join.Grid.Initial
