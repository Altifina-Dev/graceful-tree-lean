import Cut.MixRepairSeeds
import Cut.MixRepairTarget

/-!
The constants in the window dictionary. Incidence is bounded by
twelve both for the prescribed resources and for the rest of the
row. The density constant depends only on the ratio M/K.
-/

namespace Cut.MixRepair
open Rotation MixMark Finset

variable {path : Bool} {M K s : ℤ} {D : ℕ} {z : Port} {r : Resource}

theorem mem_extra (a : z ∈ tags path M) (hr : r ∈ (system path M K).extra z s) :
    ∃ v ∈ requests path M z s, r ∈ claim path (actual path M v) := by
  obtain ⟨hit,no⟩ := mem_sdiff.mp hr
  obtain ⟨u,hu,h⟩ := mem_useAll.mp hit
  have p := (candidate_assets M s (mem_tags.mp a).1).subset hu
  rcases List.mem_cons.mp p with rfl|m
  · exact (no h).elim
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  exact ⟨v,List.mem_toFinset.mpr hv,h⟩

theorem extra_bound (a : z ∈ tags path M) (K : ℤ) (r : Resource) :
    Dict.load (seeds path M K z) ((system path M K).extra z) r ≤ 12 := by
  let T (v : Port) := (seeds path M K z).filter (fun s => v ∈ requests path M z s)
  have size (v : Port) (_ : v ∈ places path M r) : (T v).card ≤ 1 :=
    card_le_one.mpr (fun _ hi _ hj =>
      request_injective (mem_tags.mp a).1 (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have bound := card_biUnion_le_card_mul _ _ _ size
  rw [mul_one] at bound
  refine le_trans (card_le_card ?_) (bound.trans (places_card ..))
  intro s hs
  obtain ⟨good,h⟩ := mem_filter.mp hs
  obtain ⟨v,hv,hr⟩ := mem_extra a h
  have edge := (mem_ports.mp (mem_rest.mp (List.mem_toFinset.mp hv)).1).1
  exact mem_biUnion.mpr ⟨v,mem_places edge hr,mem_filter.mpr ⟨good,hv⟩⟩

theorem dense (path : Bool) (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (hd : M.toNat ≤ D*K.toNat) :
    Dict.Dense (system path M K) M.toNat 18 (24000*D) 12 12 7 := by
  have pos : 0 < D := by
    by_contra hn
    rw [show D = 0 by omega, zero_mul] at hd
    omega
  refine ⟨tags_count path (by omega),target_bound path M K,
    fun _ _ _ _ => row_size path _,fun _ ha s _ => target_covered ha K s,
    fun _ ha => extra_bound ha K,?_,by omega,by decide⟩
  intro z hz
  have sz := Nat.mul_le_mul_left D (seeds_count hk hz)
  have a := Nat.mul_le_mul_right 12 (hd.trans sz)
  change M.toNat * 12 ≤ 24000*D*(seeds path M K z).card
  exact a.trans_eq (by ring)

#print axioms dense

end Cut.MixRepair
