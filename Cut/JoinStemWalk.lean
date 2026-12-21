import Cut.JoinPlacedMarks

/-!
Translate rank paths into walks on the labels used by the joining
lemma. A vertex records the opening and its global color. The two
colors are interchanged in the inner opening.
-/

namespace Cut.Join.Grid

open List

structure Vertex where
  side : Bool
  color : Bool
  rank : ℕ
  deriving DecidableEq

abbrev Step := Vertex × Vertex

variable {k N n₁ n₂ A B : ℕ} (u : Layout (2*k-1) N n₁ n₂ A B)

def Vertex.label (x : Vertex) :=
  if x.color = x.side then u.X x.side x.rank else u.Y x.side x.rank

def Vertex.fits (x : Vertex) :=
  x.rank < (if x.color = x.side then u.U x.side else u.V x.side)

def leg (e : Step) : Edge := (e.1.label u,e.2.label u)
def drawSteps (es : List Step) := es.map (leg u)

def paidEdge (e : Step) : Opening.Edge :=
  if e.1.color = e.2.color then
    .exception (min e.1.rank e.2.rank) (max e.1.rank e.2.rank - min e.1.rank e.2.rank - 1)
  else if e.1.color = e.1.side then .cross e.1.rank e.2.rank else .cross e.2.rank e.1.rank

def sameColor (e : Step) := decide (e.1.color = e.2.color)
def crossing (e : Step) := e.1.side = e.2.side ∧ e.1.color ≠ e.2.color

structure Legal (e : Step) : Prop where
  start : e.1.fits u
  finish : e.2.fits u
  same : e.1.side = e.2.side
  exception : e.1.color = e.2.color → e.1.side = true ∧ e.1.rank ≠ e.2.rank

variable {u}

theorem shade_label {x : Vertex} (h : x.fits u) :
    shade u.cut (x.label u) = x.color.toNat := by
  obtain ⟨s,c,i⟩ := x
  have := u.dimensions
  have := u.left
  have := u.positive
  cases s <;> cases c <;>
    simp [Vertex.fits,Vertex.label,Layout.X,Layout.Y,Layout.U,Layout.V,Layout.cut,shade] at h ⊢
  all_goals unfold Layout.width at *; omega

theorem legal_missed {e : Step} (he : Legal u e) :
    missed u.cut (leg u e) = sameColor e := by
  have a := shade_label he.start
  have b := shade_label he.finish
  simp only [leg,missed,sameColor,decide_eq_decide]
  have inj : ∀ c d : Bool, c.toNat = d.toNat ↔ c = d := by decide
  rw [← inj,← a,← b]
  by_cases hx : Vertex.label u e.1 ≤ u.cut <;> by_cases hy : Vertex.label u e.2 ≤ u.cut <;>
    simp [hx,hy,shade]

theorem legal_gap {e : Step} (he : Legal u e) :
    gap (leg u e) = payment N e.1.side (paidEdge e).payment := by
  obtain ⟨⟨s,c,x⟩,⟨t,d,y⟩⟩ := e
  obtain ⟨hx,hy,hs,exc⟩ := he
  change s = t at hs
  subst t
  change c = d → s = true ∧ x ≠ y at exc
  by_cases eq : c = d
  · obtain ⟨rfl,ne⟩ := exc eq
    subst d
    have := u.dimensions
    have := u.left
    have := u.positive
    cases c <;> simp [Vertex.fits,Vertex.label,leg,Layout.X,Layout.Y,Layout.U,Layout.V,
      Layout.cut,gap,paidEdge,payment,Opening.Edge.payment] at hx hy ⊢
    all_goals unfold Layout.width at *; omega
  · by_cases ec : c = s
    · have ed : d ≠ s := fun h => eq (ec.trans h.symm)
      simp [Vertex.fits,Vertex.label,leg,paidEdge,ec,ed,Ne.symm ed,Opening.Edge.payment] at hx hy ⊢
      exact (u.in_lists s hx hy).1
    · have ed : d = s := by cases c <;> cases d <;> cases s <;> simp_all
      have hh := gap_swap (u.X s y,u.Y s x)
      simp [Vertex.fits,Vertex.label,leg,paidEdge,ec,ed,Opening.Edge.payment] at hx hy ⊢
      exact hh.trans (u.in_lists s hy hx).1

def reverseSteps (es : List Step) := es.reverse.map Prod.swap

structure Route (u : Layout (2*k-1) N n₁ n₂ A B) (x y : Vertex) (es : List Step) : Prop where
  walk : Walk (x.label u) (y.label u) (drawSteps u es)
  legal : ∀ e ∈ es, Legal u e
  cross : ∀ e ∈ es, crossing e

namespace Route

variable {x y z : Vertex} {es fs : List Step}

theorem append (a : Route u x y es) (b : Route u y z fs) : Route u x z (es ++ fs) := by
  refine ⟨?_,?_,?_⟩
  · rw [drawSteps,map_append]
    exact a.walk.append b.walk
  · exact fun _ h => (mem_append.mp h).elim (a.legal _) (b.legal _)
  · exact fun _ h => (mem_append.mp h).elim (a.cross _) (b.cross _)

theorem one (xfit : x.fits u) (yfit : y.fits u) (hs : x.side = y.side)
    (hc : x.color ≠ y.color) : Route u x y [(x,y)] := by
  refine ⟨Walk.one ..,?_,?_⟩
  · intro e he
    rw [mem_singleton.mp he]
    exact ⟨xfit,yfit,hs,fun h => (hc h).elim⟩
  · intro e he
    rw [mem_singleton.mp he]
    exact ⟨hs,hc⟩

theorem rev (a : Route u x y es) : Route u y x (reverseSteps es) := by
  refine ⟨?_,?_,?_⟩
  · have eq : drawSteps u (reverseSteps es) = reflect (drawSteps u es) := by
      simp only [drawSteps,reverseSteps,reflect,map_map,map_reverse]
      rfl
    rw [eq]
    exact a.walk.reflect
  · intro e he
    obtain ⟨w,hw,rfl⟩ := mem_map.mp he
    have hw := mem_reverse.mp hw
    have h := a.legal w hw
    exact ⟨h.finish,h.start,h.same.symm,fun eq => ((a.cross w hw).2 eq.symm).elim⟩
  · intro e he
    obtain ⟨w,hw,rfl⟩ := mem_map.mp he
    obtain ⟨hs,hc⟩ := a.cross w (mem_reverse.mp hw)
    exact ⟨hs.symm,hc.symm⟩

theorem missed_none (a : Route u x y es) : (drawSteps u es).filter (missed u.cut) = [] := by
  apply filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨w,hw,rfl⟩ := mem_map.mp he
  rw [legal_missed (a.legal w hw)]
  simp [sameColor,(a.cross w hw).2]

end Route

#print axioms legal_gap
#print axioms Route.missed_none

end Cut.Join.Grid
