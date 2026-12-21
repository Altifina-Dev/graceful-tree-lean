import Cut.MixOpenCopyPools
import Cut.SiteColor
import Cut.MixPlaceLinked

/-!
The position of a traded vertex uniquely determines its role.
Window vertices receive their own seeds, and the other vertices
alternate according to the original bipartition.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

structure Pattern {T : Tree} (F : Board T) (H m : Finset T.V) (f : T.V → T.V)
    (path : Bool) (K w D n l : ℕ) where
  kind : Case
  u : Fin w → Pos path → T.V
  v : Role × Fin l → T.V
  regular : Regular F H m f path K
  valid : kind.Valid
  temp : Template F m path w D n u
  trade : Trades F m kind u l v

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

def role (x : T.V) : Option Role :=
  if h : ∃ i, a.v i = x then some (Classical.choose h).1 else none

def seed (x : T.V) : Option T.V :=
  if ∃ i j, a.u i j = x then some x else none

def slot (i : Fin w) (j : Pos path) : ↥m := ⟨_,a.temp.mobile i j⟩

def L : Layout ↥m (Option T.V) T.V where
  comp x := f x.val
  seed x := a.seed x.val
  flip x := Piles.paint T.R x.val
  role x := a.role x.val

theorem at_v (i) : a.role (a.v i) = some i.1 := by
  have h : ∃ j, a.v j = a.v i := ⟨_,rfl⟩
  rw [role,dif_pos h,a.trade.inj (Classical.choose_spec h)]

theorem decode {x : T.V} {q : Role} (h : a.role x = some q) :
    ∃ i : Fin l, a.v (q,i) = x := by
  unfold role at h
  split at h
  next b =>
    rw [← Option.some.inj h]
    exact ⟨_,Classical.choose_spec b⟩
  contradiction

theorem unused {x : T.V} (h : ∀ i, a.v i ≠ x) : a.role x = Option.none := by
  rw [role,dif_neg (by push Not; exact h)]

theorem unmarked {x : T.V} (h : ∀ i j, x ≠ a.u i j) : a.seed x = Option.none := by
  rw [seed,if_neg]
  push Not
  exact fun i j => Ne.symm (h _ _)

theorem at_u (i j) : a.seed (a.u i j) = some (a.u i j) :=
  if_pos ⟨_,_,rfl⟩

theorem private_seed (i j) (x : T.V) (h : a.seed (a.u i j) = a.seed x) : a.u i j = x := by
  rw [a.at_u] at h
  unfold seed at h
  split at h
  · exact Option.some.inj h
  contradiction

theorem near_trade {x y : T.V} {q : Role}
    (h : a.role x = some q) (e : T.G.Adj x y) :
    a.role y = Option.none ∧ a.seed x = a.seed y := by
  obtain ⟨i,rfl⟩ := a.decode h
  refine ⟨a.unused (fun j eq => a.trade.independent (q,i) j (eq.symm ▸ e)),?_⟩
  have sm := a.unmarked (fun j k => (a.trade.clear (q,i) j k).1)
  have no : ∀ j k, y ≠ a.u j k := fun j k eq => (a.trade.clear (q,i) j k).2 (eq ▸ e)
  exact sm.trans (a.unmarked no).symm

theorem different {x y : ↥m} (e : T.G.Adj x.val y.val) : a.L.flip x ≠ a.L.flip y := by
  change Piles.paint T.R x.val ≠ Piles.paint T.R y.val
  rcases T.neighbors.mp e with ⟨ne,r|r⟩
  · rw [← r,Piles.painted T.R _ (T.R.ne_root ne r)]
    cases Piles.paint T.R x.val <;> decide
  rw [← r,Piles.painted T.R _ (T.R.ne_root ne.symm r)]
  cases Piles.paint T.R y.val <;> decide

end Pattern

#print axioms Pattern.near_trade

end
end Cut.MixOpen
