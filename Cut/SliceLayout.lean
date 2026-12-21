import Cut.SliceColumns
import Cut.EndsClosed

/-!
The outside frame is the original tree on the unplaced vertices
with its edges back to the closed set. Only sites there receive
tasks. All other demands are forced by the tree.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh List BalanceDepth
open Boundary (vertices relative neighbors)
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {H : Finset V} {χ : V → Bool}
    {tag : V → V} {S : ℤ} {f : V → Slot} {L : ℕ}

theorem frame_known (p : Closed R H) (χ : V → Bool) (tag : V → V)
    (S : ℤ) (f : V → Slot) (g : Out H → Option Boundary.Task)
    (x : Out H) (w : Slot) (h : (frame R H χ tag S f g).old x = some w) :
    w ∈ (H.toList.map f).map (relative S) := by
  change (earlier R H x).map (fun y => relative S (f y)) = some w at h
  obtain ⟨y,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have a := (mem_earlier p x y).mp (Option.mem_toList.mpr e)
  exact List.mem_map_of_mem (List.mem_map_of_mem (mem_toList.mpr (mem_near.mp a).1))

theorem Split.bound (p : Split R H tag L) (c : V) :
    ((univ : Finset (Out H)).filter (fun x => tag x.val = c)).card ≤ L := by
  apply le_trans _ (p.size c)
  apply card_le_card_of_injOn Subtype.val
  · intro x hx
    exact mem_piece.mpr ⟨mem_univ _,x.property,(mem_filter.mp hx).2⟩
  exact fun _ _ _ _ e => Subtype.ext e

noncomputable def available (A H : Finset V) := A.subtype (· ∉ H)

omit [Fintype V] in
theorem available_size (A H : Finset V) : A.card ≤ (available A H).card + H.card := by
  have sub : A ⊆ (available A H).image Subtype.val ∪ H := by
    intro x hx
    by_cases h : x ∈ H
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_image.mpr ⟨⟨x,h⟩,mem_subtype.mpr hx,rfl⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

variable {A : Finset V} {w x : V} {W j l : ℕ} {ss : List Slot} {rows : List Leaf}

theorem Placed.layout (p : Placed S R w x A χ true H f) (z : Path R w x χ)
    (old : Closed R H) (sp : Split R H tag L)
    (pl : Plan S ss rows) (a : Chosen A.card S) (small : (H.card : ℤ) ≤ 3*S)
    (params : Params S L (Fintype.card V) j l (mu S).toNat W) :
    ∃ (ys ds : List ℤ) (ts : List Boundary.Task) (g : Out H → Option Boundary.Task)
      (t : Out H → ℤ) (free : Bool → Bool → List Slot),
      ((paid R H).toList.map (edgeCost R f)).Perm
        (ys.map Boundary.short ++ ds.map (fun d => ⟨true,d⟩)) ∧
      Boundary.Filling S (H.toList.map f) ys ds (cancel rows ds) ts ∧
      (∀ v u, g v = some u → v.val ∈ A) ∧
      Boundary.AttachedTo (frame R H χ tag S f g) S (H.toList.map f) ts ∧
      Boundary.Interior (frame R H χ tag S f g) t S W (ground S W) free := by
  obtain ⟨ys,ds,closed,pay,m,n⟩ := p.boundary z a.large
  have inside (u v : Out H) (h : (u,v) ∈ (direct R H χ).toList) :
      tag u.val = tag v.val ∧ χ u.val = false ∧ χ v.val = true := by
    obtain ⟨i,j,e⟩ := mem_direct.mp (mem_toList.mp h)
    exact ⟨sp.parts _ _ u.property v.property e,i,j⟩
  let noneAt (_ : Out H) : Option Boundary.Task := none
  obtain ⟨ts,g,t,free,pay',where',ok,main⟩ :=
    Boundary.assign_layout pl closed a (by rwa [m]) (available A H)
      (by have := available_size A H; omega) (frame R H χ tag S f noneAt)
      (frame_known old χ tag S f noneAt) (by rw [m,size_labels])
      (by rw [n,size_values old z.proper]) sp.bound (nodup_toList _) inside params
  exact ⟨ys,ds,ts,g,t,free,pay,pay',fun v u e => mem_subtype.mp (where' v u e),ok,main⟩

end Cut.Slice
