import Cut.MixRepairEdit
import Cut.MixOpenFrame

/-!
Interface to the chosen placement. Coordinates are local, so
adding X turns a placed label into its value in the final tree.
In a leaf window only a,x are used, with a the parent of x.
In a path window the vertices in order are a,x,y,b.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

structure Board (T : Tree) where
  P : Finset T.V
  p : T.V → ℤ

structure Window (T : Tree) where
  a : T.V
  x : T.V
  y : T.V
  b : T.V

variable {T : Tree}

def Board.labels (B : Board T) := B.P.image B.p
def Board.paid (B : Board T) := (arcs T.R B.P).image (fee T B.p)

def Board.Extends (C B : Board T) :=
  B.P ⊆ C.P ∧ Set.EqOn C.p B.p B.P

def Board.Sound (B : Board T) (X S M : ℕ) :=
  Frame T ∅ B.P B.p X S M ∧ 0 ∈ B.labels

def Window.inside (path : Bool) (w : Window T) :=
  if path then ({w.x,w.y} : Finset T.V) else {w.x}

def holes (path : Bool) (W : Finset (Window T)) := W.biUnion (Window.inside path)

def Window.anchor (B : Board T) (path : Bool) (w : Window T) :=
  Asset.anchor (B.p w.a) (if path then B.p w.b else B.p w.a)

def anchors (B : Board T) (path : Bool) (W : Finset (Window T)) :=
  W.image (Window.anchor B path)

structure Waiting (B : Board T) (path : Bool) (w : Window T) : Prop where
  left : w.a ∈ B.P
  right : path = true → w.b ∈ B.P ∧ w.a ≠ w.b
  free : Disjoint (w.inside path) B.P
  first : ∀ v, T.G.Adj w.x v ↔ v = w.a ∨ (path = true ∧ v = w.y)
  last : path = true → ∀ v, T.G.Adj w.y v ↔ v = w.x ∨ v = w.b

structure Pending (B : Board T) (path : Bool) (W : Finset (Window T)) : Prop where
  waiting : ∀ w ∈ W, Waiting B path w
  apart : (W : Set (Window T)).PairwiseDisjoint (Window.inside path)
  unique : Set.InjOn (Window.a (T := T)) W

def allOffers (S : ℕ) (A : ℕ → Finset T.V) := (range (S/10+1)).biUnion A

def factor (T : Tree) (path : Bool) (v : T.V) :=
  T.G.degree v + (if path then 0 else 1)

def Saved (B : Board T) (path : Bool) (X d : ℕ) (V : Finset T.V) :=
  (V = ∅ ∧ path = false ∧
    ∀ x, T.G.degree x % 2 = 0 → x ∈ B.P ∧ (B.p x + X) % 2 = 0) ∨
  ∃ x, V = {x} ∧ T.G.degree x ≤ d ∧ factor T path x % 2 = 1

/-- L contains the two exceptional layers, U the other missed
vertices, V the optional parity vertex. Offers can be taken from
either L or U before the remaining vertices are grown by depth. -/
structure Plan (B : Board T) (path : Bool) (W : Finset (Window T))
    (X S Δ d : ℕ) (A : ℕ → Finset T.V) (L U V : Finset T.V) : Prop where
  cover : B.P ∪ L ∪ U ∪ V ∪ holes path W = univ
  clear : Disjoint (L ∪ U ∪ V) (B.P ∪ holes path W)
  split : Disjoint L U
  last : Disjoint (L ∪ U) V
  offers : ∀ j ≤ S/10, A j ⊆ L ∪ U
  layer : path = true → L = ∅
  high : ∀ x ∈ L, T.G.degree x ≤ Δ
  earlier : ∀ x ∈ U, (near T.R (B.P ∪ L ∪ allOffers S A ∪
    U.filter (fun y => T.R.depth y ≤ T.R.depth x)) x).card ≤ 3
  saved : Saved B path X d V

end
end Cut.MixClose
