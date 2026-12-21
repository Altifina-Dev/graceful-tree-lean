import Cut.ManyCost
import Cut.ManyLift

/-! Bound the initial potential. A missing position outside the
reserved center is either in an end strip or a hole of an ordinary
low digit matching. The end strips together have fewer than twice
the number of high digits. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

variable {b h r m d : ℕ} {R S L : List Row} {f : Row → List Row}

def holes (r : ℕ) (f : Row → List Row) (i : Fin 3) (a : Row) :=
  (band r \ ((f a).map (col i)).toFinset).image (put r (col i a))

theorem few_holes (i : Fin 3) {a : Row} (p : Partial r (f a))
    (big : size r ≤ (f a).length + d) : (holes r f i a).card ≤ d := by
  have sub : ((f a).map (col i)).toFinset ⊆ band r :=
    fun _ hx => low_coord p (List.mem_toFinset.mp hx)
  refine card_image_le.trans ?_
  rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup (p.1 i),
    List.length_map,band_card]
  exact Nat.sub_le_iff_le_add'.mpr big

theorem length_le (p : Partial b S) : S.length ≤ size b := by
  have sub : (S.map (col 0)).toFinset ⊆ band b :=
    fun _ hx => low_coord p (List.mem_toFinset.mp hx)
  have := card_le_card sub
  rw [List.toFinset_card_of_nodup (p.1 0),List.length_map,band_card] at this
  exact this

theorem outside_count (grid : Grid b h R S) (cover : Covers L (band r))
    (ok : ∀ t ∈ S, Partial r (f t)) (mass : ∀ t ∈ S, size r ≤ (f t).length + d)
    (margin : size m ≤ size b * size r + 2*size b)
    (i : Fin 3) (T : List ℤ) (nd : T.Nodup) (bound : ∀ x ∈ T, x ∈ band m)
    (sep : ∀ x ∈ T, x ∉ (fill r R (fun _ => L) ++ fill r S f).map (col i)) :
    (T.filter fun x => decide (h < level r x)).length ≤ 2*size b + size b*d := by
  let G := band m \ band (radius r b)
  have gaps : G.card ≤ 2*size b := by
    by_cases small : m ≤ radius r b
    · have sub : band m ⊆ band (radius r b) := by
        intro x hx
        rw [mem_band] at hx ⊢
        omega
      rw [show G = ∅ from sdiff_eq_empty_iff_subset.mpr sub,card_empty]
      omega
    have sub : band (radius r b) ⊆ band m := by
      intro x hx
      rw [mem_band] at hx ⊢
      omega
    rw [← size_radius] at margin
    unfold G
    rw [card_sdiff_of_subset sub,band_card,band_card]
    unfold size at margin ⊢
    omega
  have cap : S.toFinset.card ≤ size b :=
    (S.toFinset_card_le.trans (show S.length ≤ (R++S).length by simp)).trans
      (length_le grid.good)
  have many := card_biUnion_le_card_mul S.toFinset (holes r f i) d
    (fun t ht => few_holes _ (ok t (List.mem_toFinset.mp ht)) (mass t (List.mem_toFinset.mp ht)))
  let U := T.filter fun x => decide (h < level r x)
  have sub : U.toFinset ⊆ G ∪ S.toFinset.biUnion (holes r f i) := by
    intro x hx
    obtain ⟨hit,hi⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    by_cases inside : x ∈ band (radius r b)
    · apply mem_union_right
      obtain ⟨u,y,eq,low,form⟩ := digits r x
      have valid : u ∈ band b := mem_band.mpr (eq.trans_le (by exact_mod_cast level_le.mpr inside))
      have ext : u ∉ band h := by
        rw [mem_band,eq]
        exact not_le.mpr (by exact_mod_cast of_decide_eq_true hi)
      have found := grid.filled i u valid ext
      rw [List.map_append,List.mem_append] at found
      have no := sep x hit
      rw [List.map_append,List.mem_append] at no
      rcases found with hR | hS
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hR
        exact (no (.inl (column.mpr ⟨a,ha,y,(cover _ _).mp low,form.symm⟩))).elim
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hS
      refine mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,mem_image.mpr
        ⟨y,mem_sdiff.mpr ⟨low,?_⟩,form.symm⟩⟩
      exact fun q => no (.inr (column.mpr ⟨a,ha,y,List.mem_toFinset.mp q,form.symm⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨bound _ hit,inside⟩)
  have estimate := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add gaps (many.trans (Nat.mul_le_mul_right _ cap))))
  rw [List.toFinset_card_of_nodup (show U.Nodup from nd.filter _)] at estimate
  exact estimate

#print axioms outside_count
end
end Cut.Many
