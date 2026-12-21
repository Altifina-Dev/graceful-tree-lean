import Cut.JoinPlacedRuns

/-!
Applying the band placement lemma on both sides. The runs start at
anchors in the outer opening and at principal or exceptional ranks in
the inner opening. Only a two-edge remainder has two old neighbors
at the same step, and those are distinct principal vertices.
-/

namespace Cut.Join.Grid.Initial

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

theorem long_port {Q : ℕ} {s : Bool} {z : Leg m} (hz : incidence z ∈ I.nextSet Q s) :
    I.side (I.port s z) = s := by
  obtain ⟨hl,hs⟩ := I.mem_incidence.mp hz
  unfold port
  split
  · exact I.root_side _
  · rename_i hn
    rw [if_neg hn] at hs
    have e := (I.kid_info hn).2.1.trans (I.selected.others _ hn hl).1
    unfold startNode
    rw [hs]
    split
    · exact e
    · exact (I.roots.same _).trans e

theorem remainder_port {Q : ℕ} {s : Bool} {i : Fin m}
    (hi : remainder i ∈ I.nextSet Q s) (b : Bool) : I.side (I.port s (i,b)) = s := by
  obtain ⟨hl,hs,_⟩ := I.mem_remainder.mp hi
  have hn : i ≠ I.cut := by rintro rfl; exact hl.not_ge I.selected.connection
  simp [port,startNode,hn]
  split
  · exact hs
  · exact (I.roots.same _).trans hs

theorem long_anchor {Q : ℕ} {z : Leg m} (hz : incidence z ∈ I.nextSet Q false)
    (bound : Q < K*h) : z ∈ I.anchors Q := by
  obtain ⟨hl,hs⟩ := I.mem_incidence.mp hz
  apply I.mem_anchors.mpr
  by_cases hn : z.1 = I.cut
  · rw [if_pos hn] at hs
    exact Or.inl (Prod.ext hn hs)
  · exact Or.inr ⟨⟨hn,(I.kid_info hn).2.1.trans (I.selected.others _ hn hl).1⟩,
      bound.trans_le hl⟩

theorem remainder_anchor {Q : ℕ} {i : Fin m} (hi : remainder i ∈ I.nextSet Q false)
    (b : Bool) : (i,b) ∈ I.anchors Q := by
  obtain ⟨hl,hs,hq⟩ := I.mem_remainder.mp hi
  have hn : i ≠ I.cut := by rintro rfl; exact hl.not_ge I.selected.connection
  exact I.mem_anchors.mpr (Or.inr ⟨⟨hn,hs⟩,hq⟩)

structure Banded (W Q : ℕ) (u v : Ranks (Leg m)) (s : Bool) (r : Ranks (Task m)) : Prop where
  placed : Run.Positioned (I.nextSet Q s) (I.nextPath W v s) (I.previous W Q u v s) g r
  band : ∀ x ∈ Run.jobs (I.nextSet Q s) (I.nextPath W v s),
    let j := Run.index (I.nextPath W v s) K x
    I.boundary s + j*(E*m) ≤ r x ∧ r x < I.boundary s + (j+1)*(E*m)

variable {I} {u v : Ranks (Leg m)} (b : I.Anchored W Q u v)

namespace Anchored

include b

theorem anchor_start {z : Leg m} (hz : z ∈ I.anchors Q) :
    v (z,1) ∈ I.previous W Q u v false false ∧ v (z,1) < I.boundary false + E*m :=
  ⟨Run.mem_updated (Run.mem_jobs.mpr ⟨hz,le_rfl,le_rfl⟩),(b.band z hz).2⟩

theorem start {s : Bool} {z : Leg m} (hs : I.side (I.port s z) = s)
    (hz : s = false → z ∈ I.anchors Q) :
    I.startRank v s z ∈ I.previous W Q u v s false ∧
    I.startRank v s z < I.boundary s + E*m := by
  cases s
  · exact b.anchor_start (hz rfl)
  · obtain ⟨hit,le⟩ := I.inner_start (W := W) (Q := Q) hs u v
    exact ⟨hit,le.trans_le (Nat.le_add_right _ _)⟩

variable (a : Parameters p K J B E h g W Q)
include a

theorem starts (s : Bool) : Run.Starts (I.nextSet Q s) (I.nextPath W v s)
    (I.previous W Q u v s) (I.boundary s) (E*m) g := by
  have pre (i) (hi : remainder i ∈ I.nextSet Q s) (c : Bool) :=
    b.start (I.remainder_port hi c) (by intro hs; subst s; exact I.remainder_anchor hi _)
  have he (z) (hz : incidence z ∈ I.nextSet Q s) :=
    b.start (I.long_port hz) (by intro hs; subst s; exact I.long_anchor hz a.long)
  have hh := a.high
  constructor
  · intro y hy
    rcases I.classify hy with ⟨i,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · have hq := (I.mem_remainder.mp hy).2.2
      have := I.depth_max a s i
      change 0 < L.len i - 2*I.depth W s i - 1
      cases s
      · change Q < L.len i at hq
        omega
      · change 2 ≤ L.len i at hq
        simp [depth]
        omega
    · simp [nextPath,incidence,extendCount]
      split <;> omega
    · simp [nextPath,extra,extendCount]
      split <;> omega
  · intro y hy
    rcases I.classify hy with ⟨i,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact pre i hy false
    · exact he z hy
    · obtain ⟨rfl,hz⟩ := I.mem_extra.mp hy
      exact ⟨I.ex_start hz u v,(I.ex_band hz).2.trans_le (Nat.le_add_right _ _)⟩
  · intro y hy hj
    rcases I.classify hy with ⟨i,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact pre i hy true
    · contradiction
    · contradiction

  · intro y hy hj hn
    rcases I.classify hy with ⟨i,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · obtain ⟨hl,_,hq⟩ := I.mem_remainder.mp hy
      have ne : i ≠ I.cut := by rintro rfl; exact hl.not_ge I.selected.connection
      change L.len i - 2*I.depth W s i - 1 = 1 at hn
      cases s
      · change Q < L.len i at hq
        have := I.depth_max a false i
        omega
      · have ho := (I.ordered true).order (I.kid i) (I.kid_info ne).1
        change I.relative true (I.parent (I.kid i)) + E ≤ I.relative true (I.kid i) at ho
        change separated g (I.startRank v true (i,false)) (I.startRank v true (i,true))
        simp [startRank,port,ne,startNode,rank,separated]
        have := a.wide
        omega
    · contradiction
    · contradiction

theorem assign (s : Bool) : ∃ r, I.Banded W Q u v s r := by
  obtain ⟨r,hp,hw⟩ := (b.starts a s).assign a.start a.band_gap
    (a.band_room (I.previous_length a u v s false) (I.previous_length a u v s true)
      (I.task_count s Q) le_rfl)
  exact ⟨r,hp,hw⟩

end Anchored

theorem place_bands (I : Initial L p K J B E h g N) (a : Parameters p K J B E h g W Q) :
    ∃ (u v : Ranks (Leg m)) (r : Bool → Ranks (Task m)), I.Anchored W Q u v ∧
      ∀ s, I.Banded W Q u v s (r s) := by
  obtain ⟨u,v,b⟩ := I.place_anchors a
  obtain ⟨r,h⟩ := Classical.axiomOfChoice (b.assign a)
  exact ⟨u,v,r,b,h⟩

#print axioms Anchored.starts
#print axioms place_bands

end Cut.Join.Grid.Initial
