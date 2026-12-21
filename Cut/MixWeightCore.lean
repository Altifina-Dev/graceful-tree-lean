import Cut.MixWeightPlan

/-! The regular forest before fixing a radius, tolerance
or reserve. All its fields are combinatorial. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


structure Core (V J C W : Type*) [Fintype V] [DecidableEq V] [Fintype W] (path : Bool) where
  p : Scheme
  L : Layout V J C
  U : Windows L path W
  s : Finset (Edge V)
  rank : V → ℕ
  others : ℕ
  ok : p.T.Valid
  valid : ∀ e ∈ s, L.Admissible e
  edges : (s.toList.map L.tag).Perm p.tags
  vertices : ((univ : Finset V).toList.map L.role).Perm (p.roles others)
  shape : U.Fits s
  order : U.Traversal s rank

namespace Core
variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (Q : Core V J C W path)

def draw {H R : ℤ} (h : 0 < H) (r : 0 ≤ R) (v : Q.p.Valid) : Draw :=
  ⟨H,R,Q.p,h,r,v⟩

def plan {H R : ℤ} {ω : ℝ} {D : Reserve path} (h : 0 < H) (r : 0 ≤ R) (v : Q.p.Valid)
    (w : 0 ≤ ω) (small : ω ≤ 1) (near : ∀ e ∈ Q.s, Layout.Near R ω e)
    (K : Correction (Q.draw h r v) D (Fintype.card W)) (F : Fixed H R path) :
    Plan V J C W path where
  d := Q.draw h r v
  D := D
  L := Q.L
  U := Q.U
  K := K
  s := Q.s
  rank := Q.rank
  ω := ω
  others := Q.others
  nonneg := w
  small := small
  regular := ⟨Q.valid,near,Q.edges,Q.vertices⟩
  shape := Q.shape
  order := Q.order
  fixed := F

theorem near {Y R : ℤ} {ω : ℝ}
    (bound : ∀ x a, Edge.contact x a ∈ Q.s → 0 ≤ a ∧ a ≤ Y)
    (range : (Y : ℝ) ≤ ω*R) : ∀ e ∈ Q.s, Layout.Near R ω e := by
  rintro (⟨x,y⟩|⟨x,u⟩) m
  · trivial
  exact ⟨(bound x u m).1,(Int.cast_le.mpr (bound x u m).2).trans range⟩

#print axioms plan
end Core

end Cut.MixWeight
