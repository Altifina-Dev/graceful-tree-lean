import Cut.PathsScale

/-!
Select the trial positions from the last block of free ranks. The
whole block may be listed in arbitrary order. The proof carves out its
initial part, checks that the replacement window lies in the incoming
strip and derives the required cost from the full positive-part width.
-/

namespace Cut.Opening
open List Exchange

/-- Containment checks at an intermediate boundary. The last ranks
form the tentative list of active marks. The new width is measured at
u+l+2e, so the first tentative mark is at least u. -/
structure Window (s : Boundary) (p : Strip) (marks : List ℕ) (u a e : ℕ) : Prop where
  room : 17*a ≤ u
  many : a ≤ marks.length
  rest : s.held ⊆ s.x
  count : s.held.length ≤ e
  new : marks ⊆ p.x
  distinct : (s.held ++ marks).Nodup
  fresh : ∀ i ∈ s.x, i < u-13*a
  low : p.t+p.w+13*a ≤ u
  high : u ≤ p.t+p.w+p.x.length
  noise : 2*p.σ ≤ a
  starts : p.births ≤ a
  before : u+2*a < p.cutoff
  late : ∀ i ∈ p.x, p.cutoff ≤ i → i ∈ marks

private theorem holes_append (xs ys : List ℕ) (a b : ℕ) :
    holes (xs ++ ys) a b ≤ holes ys a b := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hit,hout⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨hit,fun he =>
    hout (mem_toFinset.mpr (mem_append_right _ (mem_toFinset.mp he)))⟩

namespace Window

variable {s : Boundary} {p : Strip} {marks : List ℕ} {u a e l t w n c : ℕ}
    {x y z xs ys zs reserved prefixX extra dummy : List ℕ}

theorem trial (d : Window s p marks u a e)
    (r : TrialRanks t l e (p.step s marks) prefixX extra dummy)
    (f : Tails t e (p.step s marks) x y z xs ys zs reserved)
    (sc : Scale (widthAt t x y z) w n a c e t s.held.length)
    (hl : l+c = w) (ht : u+l+2*e = t) (hx : Block (p.t+p.w) p.σ p.x) :
    ∃ T : Strip.Trial, T.u = u ∧ T.a = a ∧ T.size = marks.length ∧
      (T.keep ++ T.part).Perm marks ∧ Block (u+2*e+a) (2*e) T.keep ∧ T.Valid p s := by
  have hn := sc.small
  have ha := sc.many
  have he := sc.sparse
  have hc := sc.sizes
  have hr := d.count
  have hnum : dummy.length = s.held.length := r.count
  have band : Block (t-l) (2*e) marks := r.band.remove (Perm.refl _) (by omega)
  obtain ⟨part,keep,hp,len,hb,hk⟩ := band.cut d.distinct.of_append_right d.many
  have perm : (keep ++ part).Perm marks := perm_append_comm.trans hp.symm
  have count := perm.length_eq
  rw [length_append] at count
  let T : Strip.Trial := ⟨u,part,keep⟩
  have ta : T.a = a := len
  have tu : T.u = u := rfl
  have first : ∀ i ∈ part, u ≤ i ∧ i ≤ u+2*a := by
    intro i hi
    have := hb _ hi
    omega
  have lo : ∀ i ∈ marks, u ≤ i := by
    intro i hi
    have := band _ hi
    omega
  have hd := (perm.symm.append_left s.held).nodup d.distinct
  rw [← append_assoc] at hd
  rw [show t-l+a = u+2*e+a by omega] at hk
  refine ⟨T,tu,ta,count,perm,hk,?_⟩
  constructor
  · rw [tu,ta]
    exact d.room
  · rw [ta]
    omega
  · rw [tu,ta]
    exact first
  · exact fun _ hi => d.new (perm.subset (mem_append_right _ hi))
  · exact fun _ hi => d.new (perm.subset (mem_append_left _ hi))
  · exact hd
  · rw [tu,ta]
    intro i hi
    rcases mem_append.mp hi with hi | hi
    · exact .inl (d.fresh _ (d.rest hi))
    · exact .inr (lo _ (perm.subset (mem_append_left _ hi)))
  · rw [tu,ta]
    exact d.fresh
  · rw [tu,ta]
    have sx : p.x.Nodup := r.x.of_append_right
    have h₁ := d.low
    have h₂ := d.high
    have h₃ := d.room
    exact (holes_append _ _ _ _).trans ((hx.holes sx (by omega) (by omega)).trans d.noise)
  · have H := r.window f sc hl
    dsimp only [Strip.step, T, Strip.Trial.a] at H ⊢
    unfold excess at H ⊢
    rw [len,(perm.append_left s.held).sum_eq]
    exact H
  · rw [ta]
    exact d.starts
  · rw [tu,ta]
    have := d.before
    omega
  · intro i hi hit
    rcases mem_append.mp (perm.symm.subset (d.late i hi hit)) with hkeep | hpart
    · exact hkeep
    · have := first i hpart
      have := d.before
      omega

#print axioms trial

end Window
end Cut.Opening
