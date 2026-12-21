import Cut.PileAssign

/-!
Applying any numerical completion to the original leaves. No leaf needs
to be distinguished from its siblings while choosing the numbers.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List Twin
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {K : Finset V}

noncomputable def removed (K : Finset V) : List V := Kᶜ.toList

@[simp] theorem mem_removed {x : V} : x ∈ removed K ↔ x ∉ K := by simp [removed]

theorem removed_size (K : Finset V) :
    (removed K).length + Fintype.card K = Fintype.card V := by
  simp [removed]

theorem univ_split (K : Finset V) :
    univ.toList.Perm ((univ : Finset K).toList.map Subtype.val ++ removed K) := by
  have one := (univ : Finset K).nodup_toList.map (@Subtype.val_injective V (· ∈ K))
  have two : (removed K).Nodup := nodup_toList _
  have split : ((univ : Finset K).toList.map Subtype.val).Disjoint (removed K) := by
    intro x h z
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact mem_removed.mp z y.property
  apply (perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_append.mpr ⟨one,two,
    fun _ h _ j e => split h (e.symm ▸ j)⟩)).mpr
  intro x
  simp only [mem_toList,mem_univ,List.mem_append,List.mem_map,mem_removed,true_and,true_iff]
  by_cases hx : x ∈ K
  · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
  exact Or.inr hx

namespace Prune
variable (b : Prune T R K)

noncomputable def asks (f : K → ℕ) := (removed K).map (fun v => f (b.up v))

theorem assemble (f : K → ℕ) (rs : List Row) (fits : (rs.map Row.p).Perm (b.asks f))
    (labels : (univ.toList.map f ++ rs.map Row.x).Perm (List.range (Fintype.card V)))
    (lengths : (univ.toList.map (dist b.core f) ++ rs.map Row.pay).Perm
      (List.range (Fintype.card V))) : Graceful T := by
  obtain ⟨g,hg,hc⟩ := distribute (fun v => f (b.up v)) (show (removed K).Nodup from
    nodup_toList _) fits
  let F (v : V) := if h : v ∈ K then f ⟨v,h⟩ else g v
  have yes (v : K) : F v.val = f v := dif_pos v.property
  have no (v : V) (h : v ∈ removed K) : F v = g v := dif_neg (mem_removed.mp h)
  have pay (x : K) : dist R F x.val = dist b.core f x := by
    change Nat.dist (F x.val) (F (b.up x).val) = Nat.dist (f x) (f (b.up x))
    rw [yes,yes]
  have cost (v : V) (h : v ∈ removed K) :
      dist R F v = Nat.dist (g v) (f (b.up v)) := by
    change Nat.dist (F v) (F (b.up v).val) = _
    rw [no v h,yes]
  suffices Graceful R.graph by rwa [b.graph] at this
  apply graceful_of_lists _ F
  · refine ((univ_split K).map F).trans (Perm.trans ?_ labels)
    rw [List.map_append,List.map_map,show (F ∘ Subtype.val : K → ℕ) = f from funext yes,
      List.map_congr_left no]
    exact hg.append_left _
  · refine ((univ_split K).map (dist R F)).trans (Perm.trans ?_ lengths)
    rw [List.map_append,List.map_map,show (dist R F ∘ Subtype.val : K → ℕ) =
      dist b.core f from funext pay,List.map_congr_left cost]
    exact hc.append_left _

end Prune
end Cut.Piles
