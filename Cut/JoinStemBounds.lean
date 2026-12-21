import Cut.JoinStemInventory

/-!
Every old payment is a sum of two reserved positions. All positions
that precede the final marks lie in the stated initial interval.
-/

namespace Cut.Join.Grid

open List G57

def intervalBounds (u : Bool → List ℕ) (b t : ℕ) : Prop :=
  (∀ x ∈ u false, b ≤ x ∧ x < t) ∧ (∀ x ∈ u true, 2*b ≤ x ∧ x < 2*t)

namespace Run

theorem updated_bounds {ι : Type*} {A : Finset ι} {f : ι → Run} {g T R b t : ℕ}
    {u : Bool → List ℕ} {r : Ranks ι} (h : Starts A f u T R g) (p : Positioned A f u g r)
    (hu : intervalBounds u b t) (hr : ∀ x ∈ jobs A f, b ≤ r x ∧ r x < t) :
    intervalBounds (updated A f u r) b t := by
  have rank (i : ι) (hi : i ∈ A) (j : ℕ) (hj : j ≤ (f i).n + (f i).joined.toNat) :
      b ≤ r (i,j) ∧ r (i,j) < t := by
    by_cases hz : j = 0
    · rw [hz,p.start _ hi]
      exact hu.1 _ (h.first _ hi).1
    by_cases he : j ≤ (f i).n
    · exact hr _ (mem_jobs.mpr ⟨hi,show 1 ≤ j by omega,he⟩)
    have hh : (f i).joined = true := by
      cases hl : (f i).joined <;> simp [hl] at hj ⊢
      omega
    rw [hh] at hj
    rw [show j = (f i).n + 1 by simp at hj; omega,p.finish _ hi hh]
    exact hu.1 _ (h.last _ hi hh).1
  constructor
  · intro x hx
    rcases mem_append.mp hx with e | e
    · exact hu.1 _ e
    obtain ⟨y,hy,rfl⟩ := mem_map.mp e
    exact hr _ (Finset.mem_toList.mp hy)
  · intro x hx
    rcases mem_append.mp hx with e | e
    · exact hu.2 _ e
    obtain ⟨⟨i,j⟩,hy,rfl⟩ := mem_map.mp e
    obtain ⟨hi,_,hj⟩ := mem_jobs.mp (Finset.mem_toList.mp hy)
    have h₁ := rank _ hi _ hj
    have h₂ := rank _ hi (j-1) ((Nat.sub_le _ _).trans hj)
    simp only [sumRank] at h₁ h₂ ⊢
    omega

end Run

namespace Initial

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

def startB (s : Bool) := if s then b₀ I.d I.l else h*h
def startL (s : Bool) := if s then q₀ I.d I.l else h
def floorRank (s : Bool) := I.startB s + I.startL s
def dropped (s : Bool) := if s then I.d else 0
def initialL (s : Bool) := if s then I.l else h

theorem floor_le (s : Bool) :
    I.floorRank s ≤ I.boundary s := by
  cases s
  · simp [floorRank,startB,startL,boundary,top,origin]
    omega
  · have := (I.inner.range none).1
    have := (I.inner.range none).2
    simp [floorRank,startB,startL,boundary]
    omega

theorem dropped_small (a : Parameters p K J B E h g W Q) (s : Bool) :
    I.dropped s ≤ I.startL s := by
  cases s
  · simp [dropped]
  · have := I.inner.low
    have := a.high
    have low : 1 ≤ I.l := by omega
    have := Nat.le_mul_of_pos_right (2*I.d+1) low
    simp only [dropped,startL,if_true,q₀]
    omega

namespace Placement

variable {I} (d : I.Placement W Q)
include d

theorem reserved_bounds (s : Bool) : intervalBounds (I.reserved s) (I.floorRank s) (I.lastBand s) := by
  have rank (x) : I.floorRank s ≤ I.rank s x ∧ I.rank s x < I.lastBand s := by
    have low : I.floorRank s ≤ I.base s := by
      cases s <;> simp [floorRank,startB,startL,base,origin]
      omega
    refine ⟨low.trans (Nat.le_add_right _ _),?_⟩
    apply lt_of_lt_of_le _ ((Nat.le_add_right _ _).trans (I.boundary_room s))
    cases s
    · exact I.below_top d.parameters x
    · have := (I.inner.range x).2
      have := I.wide
      change innerRanks I.z E I.d I.l I.r x < b₀ I.d I.l + 6*I.k
      omega
  constructor
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact rank y
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    have := rank y
    have := rank (I.parent y)
    omega

theorem outer_bounds : intervalBounds (I.previous W Q d.u d.v false)
    (I.floorRank false) (I.lastBand false) := by
  have prev := Run.updated_bounds (I.firstStarts d.parameters) d.anchors.early.positioned
    (d.reserved_bounds false) (by
      intro x hx
      have low : I.floorRank false ≤ I.origin := by simp [floorRank,origin,startB,startL]; omega
      exact ⟨low.trans (d.anchors.early.window _ hx).1,
        (d.anchors.early.below _ hx).trans_le ((Nat.le_add_right _ _).trans (I.boundary_room false))⟩)
  apply Run.updated_bounds (I.starts_anchor d.parameters d.anchors.early) d.anchors.placed prev
  rintro ⟨z,t⟩ ht
  obtain ⟨hz,hl,hu⟩ := Run.mem_jobs.mp ht
  change t ≤ 1 at hu
  rw [show t = 1 from Nat.le_antisymm hu hl]
  obtain ⟨le,lt⟩ := d.anchors.band _ hz
  exact ⟨(I.floor_le false).trans le,lt.trans_le (I.boundary_room false)⟩

theorem inner_bounds : intervalBounds (I.previous W Q d.u d.v true)
    (I.floorRank true) (I.lastBand true) := by
  obtain ⟨a,b⟩ := d.reserved_bounds true
  constructor
  · intro x hx
    rcases mem_append.mp hx with e | e
    · exact a x e
    obtain ⟨y,hy,hx⟩ := mem_flatMap.mp e
    obtain ⟨_,pl⟩ := I.inner.exceptions
    obtain ⟨lo,up⟩ := pl.bounds _ hy
    have := I.inner.near₁
    have high := Nat.mul_le_mul_right I.k d.parameters.bands.large
    have bound : 200*q₀ I.d I.l ≤ 201*I.k := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < J by have := d.parameters.bands.large; omega)
      linarith
    have := I.wide
    simp [tips] at hx
    simp only [floorRank,startB,startL,if_true]
    refine ⟨by omega,lt_of_lt_of_le ?_ ((Nat.le_add_right _ _).trans (I.boundary_room true))⟩
    simp only [boundary,if_true]
    omega
  · simpa [previous] using b

theorem trunk_bounds (s : Bool) : intervalBounds (d.trunk s) (I.floorRank s) (I.lastBand s) := by
  apply Run.updated_bounds (d.anchors.starts d.parameters s) (d.bands s).placed
  · cases s
    · exact d.outer_bounds
    · exact d.inner_bounds
  intro x hx
  exact ⟨(I.floor_le s).trans ((Nat.le_add_right _ _).trans ((d.bands s).band x hx).1),
    (d.bands s).upper hx⟩

#print axioms trunk_bounds

end Placement

end Initial

end Cut.Join.Grid
