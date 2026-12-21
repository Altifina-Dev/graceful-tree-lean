import Cut.MixOpenScanRun
import Cut.MixOpenSupply

/-!
Select t of the separated routes, keeping every site farther
than four steps from any of their vertices. A single site can
delete at most one route.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Tracks (T : Tree) (H : Finset T.V) (L G D t : ℕ) (z : ℕ → T.V) : Prop where
  big : 1024 ≤ L
  gap : 1 ≤ G
  root : T.R.root ∈ H
  route : ∀ i < t, T.Route H (10000*G) L D (z i)
  apart : ∀ i < t, ∀ j < t, ∀ a ≤ 2*L, ∀ b ≤ 2*L,
    T.Reach 10 (T.up (z i) a) (T.up (z j) b) → i = j

variable {T : Tree} {H U F : Finset T.V} {L G D t : ℕ} {z : ℕ → T.V}

theorem tracks (root : T.R.root ∈ H) (a : T.Routes U (10000*G) L D F)
    (large : 1024 ≤ L) (gap : 1 ≤ G) (many : t+H.card ≤ F.card) :
    ∃ z, Tracks T H L G D t z := by
  let hits (v : T.V) := F.filter fun x => ∃ j ≤ 2*L, T.Reach 4 (T.up x j) v
  have one (v) : (hits v).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨l,i,low,m⟩ := mem_filter.mp hx
    obtain ⟨r,j,b,n⟩ := mem_filter.mp hy
    by_contra ne
    exact a.apart x l y r ne i low j b ((m.append n.flip).extend (by omega))
  let R := F \ H.biUnion hits
  have count : t ≤ R.card := by
    have := card_biUnion_le_card_mul H hits 1 (fun _ _ => one _)
    have := le_card_sdiff (H.biUnion hits) F
    unfold R
    omega
  obtain ⟨z,o⟩ := ordered R (fun _ => 0) T.R.root
  have ok (i) (hi : i < t) := mem_sdiff.mp (o.mem (hi.trans_le count))
  refine ⟨z,large,gap,root,?_,?_⟩
  · intro i hi
    obtain ⟨m,n⟩ := ok i hi
    have p := a.good _ m
    refine ⟨p.early,?_,p.next,p.distinct⟩
    intro j hj v hv
    refine ⟨?_,(p.clear j hj v hv).2⟩
    intro yes
    exact n (mem_biUnion.mpr ⟨v,yes,mem_filter.mpr ⟨m,j,hj,hv⟩⟩)
  intro i hi j hj p hp q hq e
  apply o.inj (mem_range.mpr (hi.trans_le count)) (mem_range.mpr (hj.trans_le count))
  by_contra ne
  exact a.apart _ (ok i hi).1 _ (ok j hj).1 ne p hp q hq e

def dot (T : Tree) (z : ℕ → T.V) (i j : ℕ) := T.up (z i) j

namespace Tracks
variable (a : Tracks T H L G D t z) {i j u v : ℕ}
include a

theorem clear (hi : i < t) (hu : u ≤ 2*L) :
    T.Clear H D 4 (dot T z i u) := (a.route _ hi).clear u hu

theorem distinct (hi : i < t) (hu : u ≤ 2*L) (hj : j < t) (hv : v ≤ 2*L)
    (e : dot T z i u = dot T z j v) : i = j ∧ u = v := by
  have ij := a.apart i hi j hj u hu v hv (show T.Reach 10 (dot T z i u) (dot T z j v)
    by rw [e]; exact .self _ _ _)
  subst j
  exact ⟨rfl,(a.route _ hi).distinct _ hu _ hv e⟩

theorem falling (hi : i < t) (hu : u ≤ 2*L) :
    T.R.depth (T.R.parent (dot T z i u)) < T.R.depth (dot T z i u) :=
  T.R.fall _ (fun e => (a.clear hi hu).here.1 (e.symm ▸ a.root))

theorem depth (hi : i < t) (hu : u ≤ 2*L) (hv : v ≤ u) :
    T.R.depth (dot T z i u) ≤ T.R.depth (dot T z i v) := by
  induction hv with
  | refl => exact le_rfl
  | @step u h ih =>
    have sm : u ≤ 2*L := by omega
    unfold dot
    rw [T.up_succ]
    exact (a.falling hi sm).le.trans (ih sm)

theorem parent (hi : i < t) (hu : u ≤ 2*L) (hj : j < t) (hv : v ≤ 2*L)
    (e : T.R.parent (dot T z i u) = dot T z j v) : i = j ∧ u+1 = v := by
  by_cases sm : u < 2*L
  · exact a.distinct hi sm hj hv ((T.up_succ (z i) u).trans e)
  have ij : i = j := by
    have r : T.Reach 1 (dot T z i u) (dot T z j v) :=
      (Tree.Reach.start _).step (e ▸ T.up_edge _)
    exact a.apart i hi j hj u hu v hv (r.extend (by decide))
  subst j
  have fall := a.falling hi hu
  rw [e] at fall
  exact (fall.not_ge (a.depth hi hu (by omega))).elim

theorem adjacent (hi : i < t) (hu : u ≤ 2*L) (hj : j < t) (hv : v ≤ 2*L) :
    T.G.Adj (dot T z i u) (dot T z j v) ↔ i = j ∧ beside u v := by
  constructor
  · intro edge
    rcases (T.neighbors.mp edge).2 with e|e
    · obtain ⟨p,q⟩ := a.parent hi hu hj hv e
      exact ⟨p,.inl q⟩
    obtain ⟨p,q⟩ := a.parent hj hv hi hu e
    exact ⟨p.symm,.inr q⟩
  rintro ⟨rfl,e|e⟩
  · subst v
    exact (a.route _ hi).next _ hv
  subst u
  exact ((a.route _ hi).next _ hu).symm

end Tracks

#print axioms tracks
#print axioms Tracks.adjacent

end Cut.MixOpen
