import Cut.MixOpenEdges

/-!
The actual slots occupy a single component per window. On
unretained positions all neighbors are window positions,
so every edge of the layout respects the window.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

theorem part (i j) : f (a.u i j) = f (a.u i (MixWeight.Reserve.first path)) := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => rfl
  | succ j ih =>
    let k : Pos path := ⟨j,by omega⟩
    exact (a.regular.same (a.temp.mobile i ⟨j+1,hj⟩) (a.temp.mobile i k)
      ((a.temp.chain _ _ _ _).mpr ⟨rfl,.inr rfl⟩)).trans (ih k.isLt)

def win : Windows a.L path (Fin w) where
  slot := a.slot
  inj eq := a.temp.inj (congrArg Subtype.val eq)
  same := a.part
  untouched i j := a.unused (fun g => (a.trade.clear g i j).1)
  fresh i j _ h := Subtype.ext (a.private_seed i j _ h)

theorem internal (i j) (nr : ¬ retained j) (y) (e : T.G.Adj (a.u i j) y) : y ∈ m := by
  obtain ⟨k,rfl⟩ := a.temp.inside i j nr y e
  exact a.temp.mobile _ _

theorem link (i j) (y : ↥m) (e : T.G.Adj (a.u i j) y.val) :
    a.win.Linked i j y := by
  by_cases yes : a.win.Inside y
  · obtain ⟨k,l,rfl⟩ := yes
    obtain ⟨rfl,h⟩ := (a.temp.chain i j k l).mp e
    exact .inl ⟨_,h,rfl⟩
  refine .inr ⟨?_,yes⟩
  by_contra no
  obtain ⟨k,eq⟩ := a.temp.inside _ _ no _ e
  exact yes ⟨_,k,Subtype.ext eq.symm⟩

theorem shape : a.win.Fits a.s := by
  refine ⟨?_,?_,a.once⟩
  · intro g hg
    cases g with
    | contact x b =>
      intro i j eq
      subst x
      obtain ⟨y,h,e,_⟩ := (a.touch _ _).mp hg
      exact Classical.byContradiction fun no => disjoint_left.mp a.regular.away (a.internal i j no _ e) h
    | mobile x y =>
      have ed := ((a.mobile _ _).mp hg).1
      constructor
      · intro i j eq
        subst x
        exact a.link i j y ed
      intro i j eq
      subst y
      exact a.link i j x ed.symm
  intro i j k eq
  exact (a.adjacent (a.slot i j) (a.slot i k)).mpr ((a.temp.chain _ _ _ _).mpr ⟨rfl,.inl eq.symm⟩)

end Pattern

#print axioms Pattern.shape

end
end Cut.MixOpen
