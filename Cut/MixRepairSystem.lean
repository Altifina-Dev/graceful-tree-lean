import Cut.MixRepair
import Cut.MixMarkClaim
import Cut.Dict
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-!
The window dictionary uses a single perturbation s. With two free
potentials the perturbations before translation are s and 3s.
Thus the three free signed lengths have different nonzero absolute
slopes when an anchor or an internal label is fixed.
-/

namespace Cut.MixRepair
open Rotation Rotation.Point MixMark Finset
open scoped Classical
noncomputable section

def offset (a x y : ℤ) : Pot
  | p => 0
  | q => a
  | r => x
  | t => y

def origin (path : Bool) (_M : ℤ) (z : Port) (s : ℤ) : Pot :=
  let d := z.2
  let u := d/15
  let v := d/2
  if z.1 = anchorEdge then offset d (u+s) (u+3*s)
  else if z.1 = leafEdge then offset ((-d)/15+s) (-d) 0
  else if z.1 = xEdge then offset (u+s) d (u+3*s)
  else if z.1 = yEdge then offset (u+s) (u+3*s) d
  else if z.1 = middle then offset (2*s) (-v-s) (d-v-s)
  else if z.1 = last then offset (u-s) (2*s) (u-s-d)
  else
    let a := -(if path then u else v)-s
    offset a (a+d) (2*s)

def candidate (path : Bool) (M : ℤ) (z : Port) (s : ℤ) : Row :=
  realize path M (origin path M z s)

def midpoint (path : Bool) : Edge := if path then middle else first

def eligible (path : Bool) (M : ℤ) (z : Port) :=
  z.1 ∈ edges path ∧
  1000*|z.2| ≤ (if z.1 = midpoint path then 810*M else 502*M) ∧
  (path = true → z.1 = anchorEdge → 100*|z.2| ≤ 4*M) ∧
  (actual path M z).Allowed path M ∧
  (z.1 ∈ lengths path → path = true → signedCenter M z.1 + z.2 ≠ gap M)

def Apart (path : Bool) (u : Row) : Prop :=
  if path then
    u.a ≠ u.x ∧ u.a ≠ u.y ∧ u.b ≠ u.x ∧ u.b ≠ u.y ∧ u.x ≠ u.y ∧
    |u.x-u.a| ≠ |u.y-u.x| ∧ |u.x-u.a| ≠ |u.b-u.y| ∧ |u.y-u.x| ≠ |u.b-u.y|
  else u.a ≠ u.x ∧ u.a ≠ |u.x-u.a|

def tags (path : Bool) (M : ℤ) : Finset Port :=
  ((edges path).toFinset ×ˢ Icc (-M) M).filter (eligible path M)

def seeds (path : Bool) (M K : ℤ) (z : Port) :=
  (Icc 1 (K/1000)).filter (fun s => Apart path (candidate path M z s))

def system (path : Bool) (M K : ℤ) : Dict.Data Port ℤ Resource :=
  ⟨tags path M,seeds path M K,fun z => claim path (actual path M z),
    fun z s => useAll path ((candidate path M z s).assets path)⟩

def requests (path : Bool) (M : ℤ) (z : Port) (s : ℤ) :=
  (rest path z (origin path M z s)).toFinset

variable {path : Bool} {M K s : ℤ} {z : Port}

theorem mem_tags : z ∈ tags path M ↔ eligible path M z := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine mem_product.mpr ⟨List.mem_toFinset.mpr h.1,mem_Icc.mpr ?_⟩
  have a := h.2.1
  rw [abs_eq_max_neg] at a
  split at a <;> omega

theorem mem_seeds : s ∈ seeds path M K z ↔ 1 ≤ s ∧ 1000*s ≤ K ∧ Apart path (candidate path M z s) := by
  rw [seeds,mem_filter,mem_Icc,and_assoc,show s ≤ K/1000 ↔ 1000*s ≤ K by omega]

theorem tags_count (path : Bool) (h : 1 ≤ M) : (tags path M).card ≤ 18*M.toNat := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,Int.card_Icc]
  have size := (List.toFinset_card_le (edges path)).trans (edges_le path)
  exact (Nat.mul_le_mul_right _ size).trans (by omega)

theorem origin_through (M s : ℤ) (edge : z.1 ∈ edges path) :
    z ∈ ports path (origin path M z s) := by
  refine mem_ports.mpr ⟨edge,?_⟩
  obtain ⟨e,d⟩ := z
  cases path <;> simp [edges,three,six] at edge <;>
    rcases edge with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Rotation.read,col,origin,offset,anchorEdge,xEdge,yEdge,leafEdge,middle,last]

theorem candidate_assets (M s : ℤ) (edge : z.1 ∈ edges path) :
    ((candidate path M z s).assets path).Perm
      (actual path M z :: (rest path z (origin path M z s)).map (actual path M)) := by
  have h := (List.perm_cons_erase (origin_through M s edge)).map (actual path M)
  rw [List.map_cons] at h
  have eq := actual_contents path M [origin path M z s]
  simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_singleton,
    inventory] at eq
  rw [candidate,← eq]
  exact h

theorem target_covered (a : z ∈ tags path M) (K s : ℤ) :
    (system path M K).target z ⊆ (system path M K).row z s := by
  intro r hr
  exact mem_useAll.mpr ⟨_,(candidate_assets M s (mem_tags.mp a).1).symm.subset
    List.mem_cons_self,hr⟩

#print axioms candidate_assets
#print axioms target_covered

end
end Cut.MixRepair
