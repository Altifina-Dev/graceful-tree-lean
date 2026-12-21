import Cut.PathsPairs
import Cut.PathsProfile

/-!
One deterministic layer of Section 6. The numerical hypotheses use ranks
and the two sets of marked ends. They do not refer to which endpoints
belong to the same path or prescribe any merger or matching.
-/

namespace Cut.Opening
open List Exchange

structure Boundary where
  x : List ℕ
  y : List ℕ
  sums : List ℕ
  held : List ℕ
  active : List ℕ

def Boundary.balanced (s : Boundary) :=
  Moment s.x s.y s.sums (s.held ++ s.active)

structure Built (B d : ℕ) (s : Boundary) (rest active : List Path) : Prop where
  cover : Covers (rest ++ active) s.x s.y s.sums (s.held ++ s.active)
  resting : (rest.flatMap tips).Perm s.held
  live : (active.flatMap tips).Perm s.active
  bound : Bounded B d (rest ++ active)
  long : ∀ p ∈ rest, B < p.edges.length

structure Layer where
  N : ℕ
  t : ℕ
  w : ℕ
  q : ℕ
  loss : ℕ
  mergers : ℕ
  unit : ℕ
  starts : List ℕ
  doubled : List ℕ
  finish : List ℕ
  y : List ℕ
  lower : List ℕ
  upper : List ℕ

def Layer.add (L : Layer) (s : Boundary) : Boundary where
  x := s.x ++ L.starts ++ (L.doubled ++ L.finish)
  y := s.y ++ L.y
  sums := s.sums ++ (L.lower ++ L.upper)
  held := s.held
  active := L.starts ++ L.finish

def Layer.candidates (L : Layer) (s : Boundary) :=
  (s.active.filter (inBand L.t L.unit)).length

/-- On direct steps we allow for two unavailable ends per long path.
On other steps all such paths have already been set aside. -/
structure Ready (B e : ℕ) (direct : Bool) (s : Boundary) (L : Layer) : Prop where
  before : Before L.N L.t L.w L.q L.loss L.mergers
    (s.active ++ L.starts ++ L.doubled) L.y (L.doubled ++ L.finish) L.lower L.upper
  ends : 4*L.mergers ≤ L.candidates s
  spare : direct = true → 4*s.y.length + (B+1)*(4*L.mergers) ≤ (B+1)*L.candidates s
  room : 5*L.mergers + holes L.y (L.t+10*L.unit) (L.t+12*L.unit) +
    2*holes L.lower (2*L.t+13*L.unit) (2*L.t+17*L.unit) ≤ 2*L.unit+1
  dense : 2*L.N+1+L.doubled.length ≤ 2*L.w+L.q+e
  few : 2*e+L.doubled.length ≤ L.N+1
  target : (L.add s).balanced

private theorem remove_entries {xs ys : List ℕ} (h : xs.Nodup) (hs : xs ⊆ ys) :
    ∃ zs, (xs ++ zs).Perm ys := by
  obtain ⟨mid,hm,hm'⟩ := subperm_of_subset h hs
  obtain ⟨zs,hh⟩ := hm'.exists_perm_append
  exact ⟨zs,(hh.trans (hm.append_right _)).symm⟩

private theorem enough_short {s : Boundary} {L : Layer} {B d e : ℕ} {direct : Bool}
    {rest active : List Path} (h : Built B d s rest active) (r : Ready B e direct s L)
    (held : direct = false → ∀ p ∈ active, p.edges.length ≤ B) :
    4*L.mergers + 2*(active.filter (longPath B)).length ≤
      ((active.flatMap tips).filter (inBand L.t L.unit)).length := by
  rw [(h.live.filter (inBand L.t L.unit)).length_eq]
  cases direct with
  | false =>
    have hz : active.filter (longPath B) = [] :=
      filter_eq_nil_iff.mpr (fun p hp => by simp [longPath, held rfl p hp])
    rw [hz, length_nil, Nat.mul_zero, add_zero]
    exact r.ends
  | true =>
    let big := active.filter (longPath B)
    let small := active.filter (fun p => !(longPath B p))
    have perm : (rest ++ active).Perm (big ++ (small ++ rest)) := by
      rw [← append_assoc]
      exact perm_append_comm.trans ((filter_append_perm _ _).symm.append_right _)
    have hl : ∀ p ∈ big, B < p.edges.length := by
      intro p hp
      exact of_decide_eq_true (mem_filter.mp hp).2
    have hc := resting_charge h.cover perm hl
    have ht : (big.flatMap tips).length = 2*big.length := (Covers.identity big).count
    rw [ht] at hc
    have he := r.spare rfl
    change 4*L.mergers+2*big.length ≤ L.candidates s
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B+1 by omega)
    rw [Nat.mul_add]
    omega

private theorem removed_entries {ps rest : List Path} {ms : List Pairing} {s : List ℕ}
    (h : SameRows ps (rest ++ ms.flatMap Pairing.pair))
    (e : (ps.flatMap tips).Perm s) :
    (ms.flatMap Pairing.removed ++
      (rest.flatMap tips ++ ms.flatMap Pairing.remaining)).Perm s := by
  have he := h.ends.symm.trans e
  rw [flatMap_append] at he
  refine Perm.trans ?_ he
  refine Perm.trans ?_ ((Pairing.tips_split ms).symm.append_left _)
  rw [← append_assoc (rest.flatMap tips)]
  exact perm_append_comm

private theorem size_two (ms : List Pairing) (f : Pairing → List ℕ)
    (h : ∀ a, (f a).length = 2) : (ms.flatMap f).length = 2*ms.length := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    rw [flatMap_cons,length_append,h,ih,length_cons]
    omega

theorem build_layer {s : Boundary} {L : Layer} {B d e : ℕ} {direct : Bool}
    {rest active : List Path} (oracle : MatchCentered L.N e)
    (h : Built B d s rest active) (r : Ready B e direct s L)
    (held : direct = false → ∀ p ∈ active, p.edges.length ≤ B) :
    ∃ next, Built B (d+direct.toNat) (L.add s) rest next := by
  have hd := h.live.symm.nodup r.before.firstDistinct.of_append_left.of_append_left
  obtain ⟨others,ms,sub,num,short,orient,hv,hv',hz,hz'⟩ :=
    prepare_mergers active L.y L.lower hd (enough_short h r held) r.room
  obtain ⟨ys,hy⟩ := remove_entries hv hv'
  obtain ⟨low,hl⟩ := remove_entries hz hz'
  have hx := ((removed_entries orient h.live).append_right L.starts).append_right L.doubled
  rw [append_assoc (ms.flatMap Pairing.removed), append_assoc (ms.flatMap Pairing.removed)] at hx
  have nx := size_two ms Pairing.removed (fun _ => rfl)
  have nz := size_two ms Pairing.spent (fun _ => rfl)
  have profile := r.before.reduce hx hy hl (by rwa [← num]) (by rw [vias,length_map,num])
    (by rwa [← num])
  have hy' := hy.append_left s.y
  have hz'' := (hl.append_right L.upper).append_left s.sums
  rw [← append_assoc] at hy'
  rw [append_assoc, ← append_assoc] at hz''
  have hp := h.resting.append_right (L.starts ++ L.finish)
  have eq : Moment (s.x ++ L.starts ++ (L.doubled ++ L.finish))
      (s.y ++ vias ms ++ ys)
      (s.sums ++ ms.flatMap Pairing.spent ++ (low ++ L.upper))
      (rest.flatMap tips ++ (L.starts ++ L.finish)) := by
    unfold Moment
    rw [hy'.sum_eq,hz''.sum_eq,hp.sum_eq]
    exact r.target
  have same := (SameRows.perm (Perm.refl rest)).append orient
  obtain ⟨f,g,out⟩ := transition_profile oracle (same.cover h.cover) (Perm.refl _)
    profile eq r.dense r.few
  have hb := bounded_step L.starts L.doubled f g direct (same.bound h.bound) (Perm.refl _)
    (fun hd p hi => held hd p (sub hi)) short
  have tips' := out.marked
  rw [update,flatMap_append] at tips'
  exact ⟨layer L.doubled f g (others ++ ms.map Pairing.splice) L.starts,
    ⟨out.x,out.y.trans hy',out.pay.trans hz'',out.marked.trans hp⟩,h.resting,
    (perm_append_left_iff _).mp tips',hb,h.long⟩

#print axioms build_layer

end Cut.Opening
