import Cut.PathsStep

/-!
Iterate the layer theorem from interlaced squares to the final mark list.
The geometric input is a schedule consisting solely of ranks, payments,
estimates, and reserved rows. It may depend on the set of old ranks
newly held at a reservation step. No paths or pairings are input to it.
-/

namespace Cut.Opening
open List Exchange

def Boundary.hold (s : Boundary) (new live : List ℕ) : Boundary :=
  { s with held := s.held ++ new, active := live }

/-- At a direct step the old division stays fixed. At a reservation step
the newly held ends obey the same aggregate charge as the old ones. -/
def Allowed (B : ℕ) (direct : Bool) (s : Boundary) (new live : List ℕ) : Prop :=
  if direct then new = [] ∧ live = s.active else
    (new ++ live).Perm s.active ∧ (B+1)*(s.held.length+new.length) ≤ 4*s.y.length

theorem Built.select {B d : ℕ} {s : Boundary} {rest active : List Path}
    (h : Built B d s rest active) (direct : Bool) :
    ∃ new live parked moving, Allowed B direct s new live ∧
      Built B d (s.hold new live) parked moving ∧
      (direct = false → ∀ p ∈ moving, p.edges.length ≤ B) := by
  cases direct with
  | true =>
    exact ⟨[],s.active,rest,active,⟨rfl,rfl⟩,by simpa [Boundary.hold] using h, by simp⟩
  | false =>
    let big := active.filter (longPath B)
    let small := active.filter (fun p => !(longPath B p))
    have perm : (big ++ small).Perm active := filter_append_perm _ _
    have eq : (rest ++ big ++ small).Perm (rest ++ active) := by
      rw [append_assoc]
      exact perm.append_left _
    have hnew := (perm.flatMap_right tips).trans h.live
    rw [flatMap_append] at hnew
    have long (p : Path) (hp : p ∈ rest ++ big) : B < p.edges.length := by
      rcases mem_append.mp hp with hr | hb
      · exact h.long _ hr
      · exact of_decide_eq_true (mem_filter.mp hb).2
    have charge := resting_charge h.cover eq.symm long
    rw [flatMap_append,length_append,h.resting.length_eq] at charge
    have same := SameRows.perm eq.symm
    have hc := same.cover h.cover
    refine ⟨big.flatMap tips,small.flatMap tips,rest ++ big,small,⟨hnew,charge⟩,
      ⟨⟨hc.x,hc.y,hc.pay,?_⟩,?_,Perm.refl _,same.bound h.bound,long⟩,?_⟩
    · simp only [Boundary.hold,flatMap_append,append_assoc]
      exact (h.resting.append_right _)
    · rw [flatMap_append]
      exact h.resting.append_right _
    · intro _ p hp
      have h' := (mem_filter.mp hp).2
      simpa [longPath] using h'

structure Goal where
  x : List ℕ
  y : List ℕ
  sums : List ℕ
  marks : List ℕ

/-- All input lists in the goal must be simple. -/
def Goal.simple (G : Goal) := G.x.Nodup ∧ G.y.Nodup ∧ G.sums.Nodup ∧ G.marks.Nodup

/-- Final reservations, indexed by the resting ends. Their two payments
are computed here, rather than supplied as a separate list. -/
structure Completion (G : Goal) (s : Boundary) (f g : ℕ → ℕ) : Prop where
  x : (s.x ++ s.held.map g).Perm G.x
  y : (s.y ++ s.held.map f).Perm G.y
  sums : (s.sums ++ (s.held.map (fun x => x+f x) ++ s.held.map (fun x => g x+f x))).Perm G.sums
  marks : (s.held.map g ++ s.active).Perm G.marks

theorem Completion.balanced {G : Goal} {s : Boundary} {f g : ℕ → ℕ}
    (h : Completion G s f g) (ht : Moment G.x G.y G.sums G.marks) : s.balanced := by
  have he := reserve_moment s.x s.y s.sums s.active s.held f g
  unfold Boundary.balanced
  unfold Moment at ht he ⊢
  rw [← h.x.sum_eq,← h.y.sum_eq,← h.sums.sum_eq,← h.marks.sum_eq] at ht
  simp only [sum_append] at ht he ⊢
  rw [Nat.add_comm s.held.sum s.active.sum]
  apply he.mp
  omega

private theorem middle {α : Type*} (a b c : List α) :
    (a ++ b ++ c).Perm (a ++ c ++ b) := by
  rw [append_assoc,append_assoc]
  exact perm_append_comm.append_left _

theorem Built.finish {B d : ℕ} {s : Boundary} {rest active : List Path}
    {G : Goal} {f g : ℕ → ℕ} (h : Built B d s rest active)
    (last : Completion G s f g) :
    ∃ ps, Covers ps G.x G.y G.sums G.marks ∧
      ∀ p ∈ ps, 0 < p.edges.length ∧ p.edges.length ≤ 2*B+14+8*d := by
  have out := (restore (f := f) (g := g) (Covers.identity rest)
    (h.resting.map f) (h.resting.map g) (h.resting.map (fun x => x+f x))
    (h.resting.map (fun x => g x+f x))).1
  have both := out.append (Covers.identity active)
  have old := h.cover
  have hx := old.x
  have hy := old.y
  have hz := old.pay
  rw [flatMap_append] at hx hy hz
  refine ⟨_, ⟨both.x.trans ?_,both.y.trans ?_,both.pay.trans ?_,
    both.marked.trans ((h.live.append_left _).trans last.marks)⟩,
    finish_bound f g h.bound (Perm.refl _)⟩
  · exact (middle _ _ _).trans ((hx.append_right _).trans last.x)
  · exact (middle _ _ _).trans ((hy.append_right _).trans last.y)
  · exact (middle _ _ _).trans ((hz.append_right _).trans last.sums)

def directCount : List Bool → ℕ
  | [] => 0
  | flag :: flags => flag.toNat + directCount flags

/-- A schedule specifies the next numerical layer after observing which
ends rest. Its base case supplies the reserved positions at the endpoint.
D and N are the denominator and threshold in the interval theorem. -/
def Schedule (B D N : ℕ) (G : Goal) : List Bool → Boundary → Prop
  | [], s => ∃ f g, Completion G s f g
  | direct :: flags, s => ∀ new live, Allowed B direct s new live →
      ∃ L : Layer, N ≤ L.N ∧ Ready B (L.N/D) direct (s.hold new live) L ∧
        Schedule B D N G flags (L.add (s.hold new live))

theorem follow {B D N : ℕ} (oracle : ∀ n, N ≤ n → MatchCentered n (n/D))
    {G : Goal} {flags : List Bool} {s : Boundary} {rest active : List Path} {d : ℕ}
    (plan : Schedule B D N G flags s) (h : Built B d s rest active) :
    ∃ ps, Covers ps G.x G.y G.sums G.marks ∧
      ∀ p ∈ ps, 0 < p.edges.length ∧ p.edges.length ≤ 2*B+14+8*(d+directCount flags) := by
  induction flags generalizing s rest active d with
  | nil =>
    rw [Schedule] at plan
    obtain ⟨f,g,last⟩ := plan
    exact h.finish last
  | cons direct flags ih =>
    obtain ⟨new,live,parked,moving,allowed,built,held⟩ := h.select direct
    rw [Schedule] at plan
    obtain ⟨L,large,ready,next⟩ := plan new live allowed
    obtain ⟨qs,out⟩ := build_layer (oracle L.N large) built ready held
    rw [directCount,← Nat.add_assoc]
    exact ih next out

def squareStart (d l : ℕ) : Boundary :=
  let a := 2*d+1
  let b := a*l*l
  let q := a*l
  ⟨range (b+q),range b,interval d (2*b),[],interval (b-q) (2*q)⟩

theorem start {B d l : ℕ} (hl : 0 < l) (hb : 4*l-2 ≤ B) :
    Built B 0 (squareStart d l) [] (Initial.family d l) :=
  ⟨Initial.square_paths d l hl,Perm.refl _,(Initial.square_paths d l hl).marked,
    bounded_square d l B hb,by simp⟩

/-- The path cover from a finite schedule, including all endpoint, rank,
payment and length conditions. Only the direct steps enter the bound. -/
theorem scheduled_cover (matchIt : IntervalPrinciple) :
    ∃ D N : ℕ, 0 < D ∧ ∀ {d l B : ℕ} {G : Goal} {flags : List Bool},
      0 < l → 4*l-2 ≤ B → G.simple → Schedule B D N G flags (squareStart d l) →
      ∃ ps, Covers ps G.x G.y G.sums G.marks ∧ 2*ps.length = G.marks.length ∧
        (ps.flatMap Path.xs).Nodup ∧ (ps.flatMap Path.ys).Nodup ∧
        (ps.flatMap Path.sums).Nodup ∧
        ∀ p ∈ ps, 0 < p.edges.length ∧ p.edges.length ≤ 2*B+14+8*directCount flags := by
  obtain ⟨D,N,hD,oracle⟩ := matchIt
  refine ⟨D,N,hD,?_⟩
  intro d l B G flags hl hb simple plan
  obtain ⟨ps,out,len⟩ := follow oracle plan (start hl hb)
  obtain ⟨hx,hy,hz⟩ := out.simple_disjoint simple.1 simple.2.1 simple.2.2.1
  exact ⟨ps,out,out.count.symm,hx,hy,hz,by simpa only [zero_add] using len⟩

#print axioms scheduled_cover
#print axioms Completion.balanced

end Cut.Opening
