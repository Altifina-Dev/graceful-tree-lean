import Cut.PathsSplit

/-!
Derive a numerical layer from unsplit lists. The new positions and sums
may be supplied in any order. Only the set of new marks, initial and
final rank bounds and scalar inequalities are used.
-/

namespace Cut.Opening
open List Exchange

structure Strip where
  t : ℕ
  w : ℕ
  q : ℕ
  mergers : ℕ
  births : ℕ
  σ : ℕ
  δ : ℕ
  E : ℕ
  x : List ℕ
  y : List ℕ
  z : List ℕ

namespace Strip

def m (p : Strip) := 2*p.w+p.q
def N (p : Strip) := p.w+2*p.q+2*p.mergers+p.E+7*Nat.sqrt (p.w*p.q)
def unit (p : Strip) := p.w/10
def loss (p : Strip) := 2*p.δ+2*p.mergers
def cutoff (p : Strip) := p.t+p.w+p.q+2*p.mergers+p.E
def step (p : Strip) (s : Boundary) (marks : List ℕ) : Boundary :=
  ⟨s.x ++ p.x,s.y ++ p.y,s.sums ++ p.z,s.held,marks⟩

/-- All sufficiently late positions are marked and the first few new
marks can be used to start paths below the same cutoff. -/
structure Marked (p : Strip) (marks : List ℕ) : Prop where
  distinct : marks.Nodup
  sub : marks ⊆ p.x
  early : p.births ≤ (marks.filter (· < p.cutoff)).length
  late : ∀ i ∈ p.x, p.cutoff ≤ i → i ∈ marks

/-- Data before choosing any new marks. The parameter k is the required
number of new marks. The two components of the old marks can be given
in arbitrary order within each block. -/
structure Fits (p : Strip) (B e : ℕ) (direct : Bool) (s : Boundary) (k : ℕ)
    (moved core : List ℕ) : Prop where
  width : p.w ≤ p.t
  excess : 20*p.q ≤ p.w
  large : 300 ≤ Nat.sqrt (p.w*p.q)
  sparse : 3*p.loss ≤ Nat.sqrt (p.w*p.q)
  reserve : p.σ+2*p.mergers+p.births ≤ p.δ
  tolerance : p.δ ≤ p.E
  sizeX : p.x.length = p.m + p.births
  sizeY : p.y.length = p.m + p.mergers
  sizeZ : p.z.length = p.m+2*p.mergers+p.m
  balance : s.active.length+p.x.length+p.births = p.m+2*p.mergers+k
  distinctX : (s.active ++ p.x).Nodup
  distinctY : p.y.Nodup
  clean : p.z.Nodup
  old : s.active.Perm (moved ++ core)
  displaced : Block (p.t-p.w) p.E moved
  ordinary : Block (p.t-p.w+moved.length) p.δ core
  join : s.active.length + p.σ ≤ 2*p.w + p.E
  x : Block (p.t+p.w) p.σ p.x
  y : Block p.t p.δ p.y
  z : Block (2*p.t) p.σ p.z
  total : 20*(p.m+2*(moved.length*p.E + core.length*p.δ + (p.x.length+p.births-k)*p.E +
    p.y.length*p.δ + (p.m+2*p.mergers)*p.δ + 5*(p.mergers*p.m))) ≤ p.w*p.q
  left : moved.length ≤ p.w
  right : p.w+5*p.unit < s.active.length
  room : 5*p.mergers+6*p.δ ≤ 2*p.unit+1
  spare : direct = true →
    4*s.y.length + (B+1)*(4*p.mergers+2*p.δ) ≤ (B+1)*(2*p.unit+1)
  dense : 2*p.N+1+(p.x.length-k) ≤ p.m+e
  few : 2*e+(p.x.length-k) ≤ p.N+1

structure Same (a b : Boundary) : Prop where
  x : a.x.Perm b.x
  y : a.y.Perm b.y
  sums : a.sums.Perm b.sums
  resting : a.held = b.held
  live : a.active.Perm b.active

theorem Same.built {a b : Boundary} (h : Same a b)
    {B d : ℕ} {rest active : List Path} (ha : Built B d a rest active) :
    Built B d b rest active :=
  ⟨⟨ha.cover.x.trans h.x,ha.cover.y.trans h.y,ha.cover.pay.trans h.sums,
    ha.cover.marked.trans ((Perm.of_eq h.resting).append h.live)⟩,
    ha.resting.trans (Perm.of_eq h.resting),ha.live.trans h.live,ha.bound,ha.long⟩

theorem Same.balanced {a b : Boundary} (h : Same a b) (hb : b.balanced) : a.balanced := by
  unfold Boundary.balanced Moment
  rw [h.x.sum_eq,h.y.sum_eq,h.sums.sum_eq,h.resting,(h.live.append_left _).sum_eq]
  exact hb

variable {p : Strip} {B d e k : ℕ} {direct : Bool} {s : Boundary}
    {moved core marks : List ℕ}

theorem Fits.layer (h : p.Fits B e direct s k moved core)
    (hm : p.Marked marks) (hk : marks.length = k) (ht : (p.step s marks).balanced) :
    ∃ L : Layer, L.N = p.N ∧ Ranges B e p.δ p.E direct s L moved core ∧
      Same (L.add s) (p.step s marks) := by
  obtain ⟨a,b,c,hx,hm',ha,hlo⟩ :=
    roles h.distinctX.of_append_right hm.distinct hm.sub hm.early hm.late
  obtain ⟨l,u,hz,hl,bl,bu⟩ := h.z.cut h.clean
    (show p.m+2*p.mergers ≤ p.z.length by rw [h.sizeZ]; omega)
  let L : Layer := ⟨p.N,p.t,p.w,p.q,p.loss,p.mergers,p.unit,a,b,c,p.y,l,u⟩
  have same : Same (L.add s) (p.step s marks) := by
    refine ⟨?_,Perm.refl _,hz.symm.append_left _,rfl,hm'.symm⟩
    change (s.x ++ a ++ (b ++ c)).Perm (s.x ++ p.x)
    rw [append_assoc]
    exact hx.symm.append_left _
  have hn := (hx.append_left s.active).nodup h.distinctX
  rw [← append_assoc a,← append_assoc s.active,← append_assoc s.active] at hn
  have hn' := hx.nodup h.distinctX.of_append_right
  have mx := h.sizeX
  have ax := hx.length_eq
  have am := hm'.length_eq
  have az := hz.length_eq
  have sz := h.sizeZ
  have bal := h.balance
  simp only [length_append] at ax am az
  have nb : b.length = p.x.length-k := by omega
  have len : a.length+b.length = p.x.length+p.births-k := by omega
  have sm : p.m = 2*p.w+p.q := rfl
  have hw := h.width
  have hσ := h.reserve
  have he := h.tolerance
  refine ⟨L,rfl,?_,same⟩
  refine ⟨h.width,h.excess,h.large,h.sparse,le_rfl,?_,h.tolerance,?_,?_,h.sizeY,?_,
    hl,?_,hn.of_append_left,h.distinctY,hn'.of_append_right,hz.nodup h.clean,
    h.old,h.displaced,h.ordinary,?_,h.y,?_,bl.relax (by omega),?_,?_,rfl,h.left,
    h.right,h.room,h.spare,?_,?_,same.balanced ht⟩
  · simp only [L,N]
    omega
  · simp only [L,N]
    omega
  · simp only [Layer.first,Layer.m,L,length_append]
    omega
  · simp only [Layer.second,Layer.m,L,length_append]
    omega
  · change u.length = p.m
    omega
  · change Block (p.t-p.w+s.active.length) p.E (a ++ b)
    intro i hi
    have low := (h.x.perm hx) i (by rw [← append_assoc]; exact mem_append_left _ hi)
    have high := hlo i hi
    unfold cutoff at high
    have := h.join
    rw [length_append]
    omega
  · exact h.x.remove hx (by omega)
  · rw [show 2*p.t+(p.m+2*p.mergers) = 2*p.t+p.m+2*p.mergers by omega] at bu
    exact bu.translate (by omega)
  · change 20*(p.m+2*(moved.length*p.E + core.length*p.δ + (a ++ b).length*p.E +
      p.y.length*p.δ + l.length*p.δ + 5*(p.mergers*p.m))) ≤ p.w*p.q
    rw [length_append,len,hl]
    exact h.total
  · change 2*p.N+1+b.length ≤ p.m+e
    rw [nb]
    exact h.dense
  · change 2*e+b.length ≤ p.N+1
    rw [nb]
    exact h.few

theorem Fits.extend (h : p.Fits B e direct s k moved core)
    (hm : p.Marked marks) (hk : marks.length = k) (ht : (p.step s marks).balanced)
    (oracle : MatchCentered p.N e) {rest active : List Path} (ha : Built B d s rest active)
    (held : direct = false → ∀ q ∈ active, q.edges.length ≤ B) :
    ∃ next, Built B (d+direct.toNat) (p.step s marks) rest next := by
  obtain ⟨L,hn,hr,same⟩ := h.layer hm hk ht
  rw [← hn] at oracle
  obtain ⟨next,hnext⟩ := build_layer oracle ha hr.ready held
  exact ⟨next,same.built hnext⟩

#print axioms Fits.extend

end Strip
end Cut.Opening
