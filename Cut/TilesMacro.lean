import Cut.TilesLocal
import Mathlib.Data.List.Perm.Basic

/-! Scale up the local matching and turn the two blocks with their
zero in the second or third coordinate. All three global column maps
are injective and each misses exactly 56r+7 entries. -/

namespace Cut.Tiles
open Finset

def turn (b : Fin 7) (a : Row) : Row :=
  if b = 1 then ⟨a.z,a.x,a.y⟩ else if b = 2 then ⟨a.y,a.z,a.x⟩ else a

theorem turn_col (b : Fin 7) (c : Fin 3) :
    ∃ d : Fin 3, ∀ a, col c (turn b a) = col d a := by
  by_cases h : b = 1
  · rcases col_cases c with rfl | rfl | rfl
    · exact ⟨2,fun _ => by rw [h]; rfl⟩
    · exact ⟨0,fun _ => by rw [h]; rfl⟩
    · exact ⟨1,fun _ => by rw [h]; rfl⟩
  by_cases h' : b = 2
  · rcases col_cases c with rfl | rfl | rfl
    · exact ⟨1,fun _ => by rw [h']; rfl⟩
    · exact ⟨2,fun _ => by rw [h']; rfl⟩
    · exact ⟨0,fun _ => by rw [h']; rfl⟩
  exact ⟨c,fun a => by simp [turn,h,h']⟩

def expand (h : ℕ) (b : Fin 7) (a : Row) : Row :=
  ⟨(base b).x*(16*(h : ℤ))+(turn b a).x,
    (base b).y*(16*(h : ℤ))+(turn b a).y,
    (base b).z*(16*(h : ℤ))+(turn b a).z⟩

theorem expand_total (h : ℕ) (b : Fin 7) {a : Row} (ha : a.Balanced) :
    (expand h b a).Balanced := by
  have ht : (turn b a).Balanced := by
    unfold Row.Balanced at ha ⊢
    unfold turn
    split
    · dsimp
      omega
    split
    · dsimp
      omega
    · exact ha
  have he := congrArg (fun z : ℤ => z*(16*(h : ℤ))) (base_total b)
  simp only [add_mul,zero_mul] at he
  simp only [Row.Balanced,expand] at ht ⊢
  omega

theorem expand_col (h : ℕ) (b : Fin 7) (a : Row) (c : Fin 3) :
    col c (expand h b a) = col c (base b)*(16*(h : ℤ)) + col c (turn b a) := by
  rcases col_cases c with rfl | rfl | rfl <;> rfl

abbrev Key := Fin 7 × Tile
def keys (h r : ℕ) : Finset Key := univ ×ˢ tiles h r
def entry (h r : ℕ) (k : Key) := expand h k.1 (tileRow h r k.2)
noncomputable def matching (h r : ℕ) := (keys h r).toList.map (entry h r)
def window (h : ℕ) := Ico (-56*(h : ℤ)) (56*(h : ℤ))

variable {h r : ℕ} {a : Row}

theorem mem_matching :
    a ∈ matching h r ↔ ∃ b u, u ∈ tiles h r ∧ expand h b (tileRow h r u) = a := by
  simp [matching,keys,entry]

theorem matching_total (ha : a ∈ matching h r) : a.Balanced := by
  obtain ⟨b,u,_,rfl⟩ := mem_matching.mp ha
  exact expand_total h b (tile_total h r u)

theorem matching_length (hr : r ≤ h) (hh : 0 < h) :
    (matching h r).length + 56*r + 7 = 112*h := by
  simp only [matching,keys,List.length_map,length_toList,card_product,card_univ,
    Fintype.card_fin]
  have := tiles_count hr hh
  omega

theorem turned_bounds (hr : 0 < r) {u : Tile} (hu : u ∈ tiles h r)
    (b : Fin 7) (c : Fin 3) :
    0 ≤ col c (turn b (tileRow h r u)) + 8*(h : ℤ) ∧
      col c (turn b (tileRow h r u)) + 8*(h : ℤ) < 16*(h : ℤ) := by
  obtain ⟨d,hd⟩ := turn_col b c
  rw [hd]
  have := tile_bounds hr hu d
  omega

theorem matching_bounds (hr : 0 < r) (ha : a ∈ matching h r) (c : Fin 3) :
    col c a ∈ window h := by
  obtain ⟨b,u,hu,rfl⟩ := mem_matching.mp ha
  rw [window,mem_Ico,expand_col]
  have := digit_bound (by omega) (base_bounds b c) (turned_bounds hr hu b c)
  omega

theorem entry_injective (hr : r % 2 = 1) (c : Fin 3) :
    Set.InjOn (fun k => col c (entry h r k)) ↑(keys h r) := by
  rintro ⟨b,u⟩ hu ⟨b',w⟩ hw eq
  have hu' : u ∈ tiles h r := (mem_product.mp hu).2
  have hw' : w ∈ tiles h r := (mem_product.mp hw).2
  simp only [entry,expand_col] at eq
  have hp : 0 < r := by omega
  obtain ⟨e,f⟩ := digit_sep (turned_bounds hp hu' b c) (turned_bounds hp hw' b' c)
    (a := col c (base b)) (b := col c (base b')) (by omega)
  obtain rfl := base_sep _ _ _ e
  obtain ⟨d,hd⟩ := turn_col b c
  rw [hd,hd] at f
  exact Prod.ext rfl (tile_injective hr d hu' hw' (add_right_cancel f))

theorem matching_nodup (hr : r % 2 = 1) (c : Fin 3) :
    ((matching h r).map (col c)).Nodup := by
  rw [matching,List.map_map]
  exact (keys h r).nodup_toList.map_on (fun _ hu _ hw =>
    entry_injective hr c (mem_toList.mp hu) (mem_toList.mp hw))

theorem matching_gaps (hr : r % 2 = 1) (hrh : r ≤ h) (c : Fin 3) :
    (window h \ ((matching h r).map (col c)).toFinset).card = 56*r+7 := by
  have sub : ((matching h r).map (col c)).toFinset ⊆ window h := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact matching_bounds (by omega) ha c
  rw [card_sdiff_of_subset sub,List.toFinset_card_of_nodup (matching_nodup hr c),
    List.length_map,window,Int.card_Ico]
  have := matching_length hrh (by omega)
  omega

#print axioms matching_total
#print axioms matching_nodup
#print axioms matching_gaps

end Cut.Tiles
