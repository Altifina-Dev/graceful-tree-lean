import Cut.PathsWindow

/-!
Finite path-cover theorem in terms of windows and rank bounds. The
geometric hypotheses concern lists of integers only. They prescribe
neither path choices, pairings, nor the division of sums. A trial
window may have any cost consistent with its full width and local
cutoffs. The final moment is derived from the prescribed part.
-/

namespace Cut.Opening
open List Exchange

/-- All width comparisons refer to the free lists supplied in the
window. They may extend beyond the final prefixes. -/
def LocalWidth (s : Boundary) (p : Strip) (marks : List ℕ) (u a e : ℕ) : Prop :=
  ∃ (t l w n c : ℕ) (prefixX extra dummy x y z xs ys zs reserved : List ℕ),
    Window s p marks u a e ∧ TrialRanks t l e (p.step s marks) prefixX extra dummy ∧
    Tails t e (p.step s marks) x y z xs ys zs reserved ∧
    Scale (widthAt t x y z) w n a c e t s.held.length ∧ l+c = w ∧ u+l+2*e = t

/-- At each intermediate boundary allow every choice of ranks in the
specified replacement band with the correct number, simplicity and
moment. The last boundary uses the designated mark list. -/
def Geometry (B D N : ℕ) (G : Goal) (last : Bool) : List Bool → Boundary → Prop
  | [], s => ∀ new live, Allowed B last s new live →
      ∃ (p : Strip) (moved core marks : List ℕ) (f g : ℕ → ℕ), N ≤ p.N ∧
        p.Fits B (p.N/D) last (s.hold new live) marks.length moved core ∧
        p.Marked marks ∧ Completion G (p.step (s.hold new live) marks) f g
  | direct :: flags, s => ∀ new live, Allowed B direct s new live →
      let b := s.hold new live
      ∃ (p : Strip) (moved core marks : List ℕ) (u a e : ℕ), N ≤ p.N ∧
        p.Fits B (p.N/D) direct b marks.length moved core ∧ LocalWidth b p marks u a e ∧
        ∀ (keep part ms : List ℕ), (keep ++ part).Perm marks → part.length = a →
          (∀ i ∈ part, u ≤ i ∧ i ≤ u+2*a) → Block (u+2*e+a) (2*e) keep → ms.length = a →
          (∀ i ∈ ms, u-13*a ≤ i ∧ i ≤ u-a) →
          p.Marked (keep ++ ms) → (b.held ++ (keep ++ ms)).Nodup →
          (p.step b (keep ++ ms)).balanced →
          Geometry B D N G last flags (p.step b (keep ++ ms))

theorem Geometry.plan {B D N : ℕ} {G : Goal} {last : Bool} {flags : List Bool} {s : Boundary}
    (h : Geometry B D N G last flags s) : Itinerary B D N G last flags s := by
  induction flags generalizing s with
  | nil =>
    rw [Geometry] at h
    rw [Itinerary]
    exact h
  | cons direct flags ih =>
    rw [Geometry] at h
    rw [Itinerary]
    intro new live allowed
    obtain ⟨p,moved,core,marks,u,a,e,large,fits,localWidth,next⟩ := h new live allowed
    obtain ⟨t,l,w,n,c,prefixX,extra,dummy,x,y,z,xs,ys,zs,reserved,
      win,ranks,tails,scale,hl,ht⟩ := localWidth
    obtain ⟨T,hu,ha,hk,perm,block,valid⟩ := win.trial ranks tails scale hl ht fits.x
    refine ⟨p,moved,core,T,large,hk.symm ▸ fits,valid,?_⟩
    intro ms choice
    apply ih
    subst u a
    exact next T.keep T.part ms perm rfl valid.band block choice.size choice.band
      choice.marked choice.distinct choice.target

/-- The final inventory after completing the opening by short free
paths. Only the permission to apply interval matching and the finite
geometric data for the strips are assumed in addition to the partition
and the exceptional-edge identity. -/
theorem finite_cover (matchIt : IntervalPrinciple) :
    ∃ D N : ℕ, 0 < D ∧ ∀ {d l B U V p k : ℕ} {Δ : ℤ}
      {x y sums marks px py pm : List ℕ} {es : List Edge} {last : Bool} {flags : List Bool},
      0 < l → 4*l-2 ≤ B → 0 < k → p = 2*k-1 → p ≤ U → (U : ℤ)-V = k-1+Δ →
      Partition U V p k x y sums marks px py pm es →
      2*(weight px py pm es + (es.map Edge.correction).sum) =
        2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) →
      Geometry B D N ⟨x,y,sums,marks⟩ last flags (squareStart d l) →
      ∃ ps : List Path, (ps.flatMap Path.xs ++ px).Perm (range U) ∧
        (ps.flatMap Path.ys ++ py).Perm (range V) ∧
        (ps.flatMap Path.sums ++ es.map Edge.payment).Perm (range (U+V-k)) ∧
        (ps.flatMap tips ++ pm).Perm (interval (U-p) p) ∧
        2*ps.length + pm.length = p ∧
        ∀ q ∈ ps, 0 < q.edges.length ∧
          q.edges.length ≤ 2*B+14+8*(directCount flags+last.toNat) := by
  obtain ⟨D,N,hD,cover⟩ := cover_from_strips matchIt
  refine ⟨D,N,hD,?_⟩
  intro d l B U V p k Δ x y sums marks px py pm es last flags hl hb hk hp hu hd h eq geo
  exact cover hl hb hk hp hu hd h eq geo.plan

#print axioms Geometry.plan
#print axioms finite_cover

end Cut.Opening
