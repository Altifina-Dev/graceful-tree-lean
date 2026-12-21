import Cut.MixWeightForest
import Cut.MixWeightReserve

/-! A window has two or four successive vertices. Off the window
only its retained positions may have neighbors. All its positions
use fresh seeds and do not participate in an exchange. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def retained {path : Bool} (i : Pos path) : Prop :=
  i.val = 0 ∨ (path ∧ i.val+1 = arity path)

variable {V J C W : Type*} {path : Bool} {L : Layout V J C}

structure Windows (L : Layout V J C) (path : Bool) (W : Type*) where
  slot : W → Pos path → V
  inj : ∀ {w i u j}, slot w i = slot u j → w = u ∧ i = j
  same : ∀ w i, L.comp (slot w i) = L.comp (slot w (Reserve.first path))
  untouched : ∀ w i, L.role (slot w i) = none
  fresh : ∀ w i x, L.seed (slot w i) = L.seed x → slot w i = x

namespace Windows
variable (U : Windows L path W)

def Inside (x : V) := ∃ w i, U.slot w i = x

def Linked (w : W) (i : Pos path) (y : V) :=
  (∃ j : Pos path, (i.val+1 = j.val ∨ j.val+1 = i.val) ∧ U.slot w j = y) ∨
    (retained i ∧ ¬ U.Inside y)

def Respects : Edge V → Prop
  | .mobile x y => (∀ w i, U.slot w i = x → U.Linked w i y) ∧
                   (∀ w i, U.slot w i = y → U.Linked w i x)
  | .contact x _ => ∀ w i, U.slot w i = x → retained i

structure Fits (s : Finset (Edge V)) : Prop where
  respect : ∀ e ∈ s, U.Respects e
  consecutive : ∀ (w : W) (i j : Pos path), j.val = i.val+1 →
    Edge.mobile (U.slot w i) (U.slot w j) ∈ s ∨
    Edge.mobile (U.slot w j) (U.slot w i) ∈ s
  oriented : ∀ x y, Edge.mobile x y ∈ s → Edge.mobile y x ∉ s

end Windows

end Cut.MixWeight
