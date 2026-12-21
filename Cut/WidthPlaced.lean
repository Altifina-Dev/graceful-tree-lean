import Cut.WidthBands
import Cut.WidthPrefix
import Cut.JoinPlacedMarks

/-!
Cost of the placed paths in both openings. The scale includes
the final gap before the marks. A single bound on total cost suffices
for every cut in the late part of either opening.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {u v : Ranks (Leg m)} {s : Bool}
    {r : Ranks (Task m)}

def scale (J h B m : ℕ) := J*(h+B*m)

variable (a : Parameters p K J B E h g W Q)
include a

theorem k_small (I : Initial L p K J B E h g N) :
    10*I.k ≤ scale J h B m := by
  have := Nat.mul_le_mul_right (h+B*m) a.bands.large
  have := I.upper
  unfold scale
  omega

theorem m_small (I : Initial L p K J B E h g N) : m ≤ I.k := by
  have := grid_small a.bands.large a.bands.unit I.lower
  have := Nat.le_mul_of_pos_left m a.bands.pos
  omega

theorem step_small : (K+1)*(E*m) ≤ scale J h B m := by
  have h₁ := Nat.mul_le_mul_right m a.bands.stride
  have := Nat.le_mul_of_pos_left (h+B*m) (show 0 < J by have := a.bands.large; omega)
  rw [Nat.mul_assoc 10000,Nat.mul_assoc 10000,Nat.mul_assoc (K+1)] at h₁
  unfold scale
  omega

variable (b : I.Anchored W Q u v) (c : I.Banded W Q u v s r)
include b

theorem start_low {z : Leg m} (hz : s = false → z ∈ I.anchors Q) :
    I.boundary s ≤ I.startRank v s z + scale J h B m := by
  cases s
  · exact (b.band z (hz rfl)).1.trans (Nat.le_add_right _ _)
  · have := k_small a I
    change b₀ I.d I.l + 6*I.k ≤ b₀ I.d I.l + q₀ I.d I.l + I.r + E*I.z (I.port true z) + _
    omega

include c

theorem band_path {y : Task m} (hy : y ∈ I.nextSet Q s) :
    BandPath (I.boundary s) (E*m) K (scale J h B m) (I.nextPath W v s y)
      (fun i => r (y,i)) := by
  have h := b.starts a s
  refine ⟨a.start,step_small a,?_,?_,?_⟩
  · rw [c.placed.start y hy]
    refine ⟨?_,(h.first _ hy).2⟩
    rcases I.classify hy with ⟨i,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact start_low a b (z := (i,false)) (by intro hs; subst s; exact I.remainder_anchor hy _)
    · exact start_low a b (z := z) (by intro hs; subst s; exact I.long_anchor hy a.long)
    · obtain ⟨rfl,_⟩ := I.mem_extra.mp hy
      have := k_small a I
      change b₀ I.d I.l + 6*I.k ≤ I.exRank z + _
      unfold Initial.exRank
      omega
  · intro hj
    rw [c.placed.finish y hy hj]
    refine ⟨?_,(h.last _ hy hj).2⟩
    rcases I.classify hy with ⟨i,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact start_low a b (z := (i,true)) (by intro hs; subst s; exact I.remainder_anchor hy _)
    · contradiction
    · contradiction
  · intro i hl hu
    exact c.band (y,i) (Run.mem_jobs.mpr ⟨hy,hl,hu⟩)

omit b in
theorem mark_step {y : Task m} (hy : y ∈ I.targets Q s) :
    I.lastPos W v s r y ≤ I.lastRank W Q v s r y ∧
    I.lastRank W Q v s r y ≤ I.lastPos W v s r y + 2*scale J h B m := by
  have hm := I.target_mem hy v r W
  have hl := (c.marks a).fresh _ hm
  have hu := ((c.marks a).window _ hm).2
  obtain ⟨lp,up⟩ := c.span a hy
  have step : I.lastBand s ≤ lowBand (I.boundary s) h K (E*m)+I.k :=
    (a.bands.predecessors I.lower I.upper 0 _).1
  have off : (if s then 0 else I.offset) ≤ 2*I.k := by
    have := I.adjust
    split <;> omega
  have hf : I.finalRank s = I.lastBand s + scale J h B m + (if s then 0 else I.offset) := rfl
  have := k_small a I
  unfold Initial.lastRank
  omega

#print axioms band_path
#print axioms mark_step

end Cut.Join.Grid.Width
