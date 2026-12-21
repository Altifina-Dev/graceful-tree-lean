import Cut.PathsTrial

/-!
The endpoint of Section 6 from finite numerical hypotheses on the
strips. Start with interlaced squares. A proper intermediate strip uses
the trial-mark theorem. A final strip uses the prescribed marks. Its
moment follows from the target identity including the exceptional edges.
-/

namespace Cut.Opening
open List Exchange

/-- Each strip supplies the new X and Y positions and all available
sums together. The final strip identifies positions saved for resting
paths. At all earlier strips one supplies trial ranks only. All branches
depend solely on ranks and their partition into active and resting ones. -/
def Itinerary (B D N : ℕ) (G : Goal) (last : Bool) : List Bool → Boundary → Prop
  | [], s => ∀ new live, Allowed B last s new live →
      ∃ (p : Strip) (moved core marks : List ℕ) (f g : ℕ → ℕ), N ≤ p.N ∧
        p.Fits B (p.N/D) last (s.hold new live) marks.length moved core ∧
        p.Marked marks ∧ Completion G (p.step (s.hold new live) marks) f g
  | direct :: flags, s => ∀ new live, Allowed B direct s new live →
      ∃ (p : Strip) (moved core : List ℕ) (T : Strip.Trial), N ≤ p.N ∧
        p.Fits B (p.N/D) direct (s.hold new live) T.size moved core ∧
        T.Valid p (s.hold new live) ∧
        ∀ ms, T.Choice p (s.hold new live) ms →
          Itinerary B D N G last flags (p.step (s.hold new live) (T.keep ++ ms))

theorem Itinerary.cover {B D N : ℕ} (oracle : ∀ n, N ≤ n → MatchCentered n (n/D))
    {G : Goal} {last : Bool} {flags : List Bool} {s : Boundary} {d : ℕ}
    {rest active : List Path} (plan : Itinerary B D N G last flags s)
    (ht : Moment G.x G.y G.sums G.marks) (h : Built B d s rest active) :
    ∃ ps, Covers ps G.x G.y G.sums G.marks ∧
      ∀ p ∈ ps, 0 < p.edges.length ∧
        p.edges.length ≤ 2*B+14+8*(d+directCount flags+last.toNat) := by
  induction flags generalizing s d rest active with
  | nil =>
    obtain ⟨new,live,parked,moving,allowed,built,held⟩ := h.select last
    rw [Itinerary] at plan
    obtain ⟨p,moved,core,marks,f,g,large,fits,marked,finish⟩ := plan new live allowed
    obtain ⟨next,hnext⟩ := fits.extend marked rfl (finish.balanced ht)
      (oracle p.N large) built held
    rw [directCount,add_zero]
    exact hnext.finish finish
  | cons direct flags ih =>
    obtain ⟨new,live,parked,moving,allowed,built,held⟩ := h.select direct
    rw [Itinerary] at plan
    obtain ⟨p,moved,core,T,large,fits,trial,next⟩ := plan new live allowed
    obtain ⟨ms,chosen⟩ := trial.choose
    obtain ⟨qs,out⟩ := fits.extend chosen.marked
      (by rw [length_append,chosen.size]; rfl) chosen.target (oracle p.N large) built held
    rw [directCount,← Nat.add_assoc d]
    exact ih (next ms chosen) out

/-- Insert the free paths among the prescribed positions and edges,
with a uniform length bound depending only on the threshold and number
of direct steps. The only other theorem assumed is interval matching. -/
theorem cover_from_strips (matchIt : IntervalPrinciple) :
    ∃ D N : ℕ, 0 < D ∧ ∀ {d l B U V p k : ℕ} {Δ : ℤ}
      {x y sums marks px py pm : List ℕ} {es : List Edge} {last : Bool} {flags : List Bool},
      0 < l → 4*l-2 ≤ B → 0 < k → p = 2*k-1 → p ≤ U → (U : ℤ)-V = k-1+Δ →
      Partition U V p k x y sums marks px py pm es →
      2*(weight px py pm es + (es.map Edge.correction).sum) =
        2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) →
      Itinerary B D N ⟨x,y,sums,marks⟩ last flags (squareStart d l) →
      ∃ ps : List Path, (ps.flatMap Path.xs ++ px).Perm (range U) ∧
        (ps.flatMap Path.ys ++ py).Perm (range V) ∧
        (ps.flatMap Path.sums ++ es.map Edge.payment).Perm (range (U+V-k)) ∧
        (ps.flatMap tips ++ pm).Perm (interval (U-p) p) ∧
        2*ps.length + pm.length = p ∧
        ∀ q ∈ ps, 0 < q.edges.length ∧
          q.edges.length ≤ 2*B+14+8*(directCount flags+last.toNat) := by
  obtain ⟨D,N,hD,oracle⟩ := matchIt
  refine ⟨D,N,hD,?_⟩
  intro d l B U V p k Δ x y sums marks px py pm es last flags hl hb hk hp hu hd h eq plan
  have ht := (final_moment hk hp hu hd h).mpr eq
  obtain ⟨ps,hc,len⟩ := plan.cover oracle ht (start hl hb)
  obtain ⟨hx,hy,hz,hm,hn⟩ := h.complete hc
  exact ⟨ps,hx,hy,hz,hm,hn,by simpa only [zero_add] using len⟩

#print axioms Itinerary.cover
#print axioms cover_from_strips

end Cut.Opening
