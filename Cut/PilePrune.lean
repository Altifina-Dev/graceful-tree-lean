import Cut.PileKeep
import Cut.PileBare

/-!
The retained witnesses rule out two possible complications.
Every nonspecial parent that still needs a leaf has a neighbor
outside the distinguished pair. And if the reduced tree has
only leaves off the three-vertex path, the path is the whole core.
-/

namespace Cut.Piles.Trim

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {K : Finset V} {u v : K}
    (b : Trim T R K u.val v.val)

theorem eligible (hu : T.degree u.val ≠ 1) (hv : T.degree v.val ≠ 1) :
    Double.Eligible b.core b.active u v := by
  intro x hx xu xv
  obtain ⟨y,hy,ey⟩ := hx
  have py : y ∈ pile T x := b.toBased.in_pile.mpr
    ⟨b.leaf (mem_removed.mp hy),congrArg Subtype.val ey⟩
  obtain ⟨z,hz,hp⟩ := b.witness x (fun e => xu (Subtype.ext e)) (fun e => xv (Subtype.ext e))
    ⟨y,py⟩
  obtain ⟨edge,leaf⟩ := mem_pile.mp hp
  have diff (a : K) (h : T.degree a.val ≠ 1) : (⟨z,hz⟩ : K) ≠ a := by
    intro he
    have e : z = a.val := congrArg Subtype.val he
    exact h (e ▸ leaf)
  exact ⟨⟨z,hz⟩,(b.inside _ _).mpr edge,diff u hu,diff v hv⟩

theorem no_extra {x : K} (inactive : ¬ b.active x)
    (ends : b.core.graph.Adj u x ∨ b.core.graph.Adj v x)
    (one : ∀ z t, b.core.graph.Adj x z → b.core.graph.Adj x t → z = t) : False := by
  have inK (z : V) (hz : T.Adj x z) : z ∈ K := by
    by_contra outside
    have hp : z ∈ pile T x := mem_pile.mpr ⟨hz,b.leaf outside⟩
    exact inactive ⟨z,mem_removed.mpr outside,Subtype.ext (b.toBased.in_pile.mp hp).2⟩
  have unique (y : K) (e : b.core.graph.Adj y x) : x.val ∈ pile T y := by
    apply mem_pile.mpr
    refine ⟨(b.inside _ _).mp e,?_⟩
    rw [← T.card_neighborFinset_eq_degree,card_eq_one]
    refine ⟨y,?_⟩
    ext z
    rw [T.mem_neighborFinset,mem_singleton]
    constructor
    · intro hz
      exact congrArg Subtype.val (one ⟨z,inK z hz⟩ y ((b.inside _ _).mpr hz) e.symm)
    rintro rfl
    exact (b.inside _ _).mp e.symm
  exact b.clear x x.property (ends.imp (unique _) (unique _))

theorem finish_bare (ne : u ≠ v) (hr : R.root = u.val)
    (h : Double.Bare b.core b.active u v) : Graceful T := by
  apply bare b.toPrune ne h (Subtype.ext hr)
  obtain ⟨w,_,_,one,act⟩ := h
  have only (x : K) : x = u ∨ x = v ∨ x = w := by
    by_cases hu : x = u
    · exact .inl hu
    by_cases hv : x = v
    · exact .inr (.inl hv)
    by_cases hw : x = w
    · exact .inr (.inr hw)
    have inactive : ¬ b.active x := fun hx => (act x hx).elim hu hv
    exact (b.no_extra inactive (one x hu hv hw).1 (one x hu hv hw).2).elim
  intro z a c
  have ez := ((only z).resolve_left a.ne.symm).resolve_left c.ne
  exact ez.symm ▸ only

end Cut.Piles.Trim
