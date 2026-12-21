import Cut.ScaleHighBase

/-!
Between two consecutive multiples of four the three original entries
are represented by one odd half-unit. The inverse coordinate gives
a direct disjointness and coverage test, including at a truncation.
-/

namespace Cut.ScaleHigh
open List

def pack (d : ℤ) := if d % 2 = 0 then [2*d] else [2*d-1,2*d,2*d+1]

def origin (z : ℤ) := 2*(z/4) + if z % 4 = 0 then 0 else 1

def Slot.expand (s : Slot) : List Slot := (pack s.depth).map (fun d => ⟨s.high,d⟩)

/-- Use the same units for the outer endpoint P and the slot. -/
def Slot.label (P : ℤ) (s : Slot) : ℤ := if s.high then P-s.depth else s.depth

def Slot.back (s : Slot) : Slot := ⟨s.high,origin s.depth⟩

variable {i j k P : ℤ} {s t : Slot}

theorem mem_pack : i ∈ pack j ↔ origin i = j := by
  simp only [pack,origin]
  split <;> simp only [mem_cons,not_mem_nil,or_false] <;> split <;> omega

theorem pack_range (h : i ∈ pack j) : 2*j-1 ≤ i ∧ i ≤ 2*j+1 := by
  unfold pack at h
  split at h <;> simp only [mem_cons,not_mem_nil,or_false] at h <;> omega

theorem pack_clean (j : ℤ) : (pack j).Nodup := by
  unfold pack
  split <;> simp
  omega

theorem pack_size (j : ℤ) : (pack j).length ≤ 3 := by
  unfold pack
  split <;> simp

theorem pack_single (e : j % 2 = 0) : pack j = [2*j] := if_pos e

theorem origin_even (e : j % 2 = 0) : origin (2*j) = j := by
  rw [← mem_pack,pack_single e]
  simp

theorem pack_shift (e : k % 2 = 0) (j : ℤ) :
    (pack j).map (2*k+·) = pack (k+j) := by
  have p : (k+j)%2 = j%2 := by omega
  unfold pack
  rw [p]
  split <;> simp <;> omega

theorem pack_reflect (e : k % 2 = 0) (j : ℤ) :
    ((pack j).map (2*k-·)).Perm (pack (k-j)) := by
  have p : (k-j)%2 = j%2 := by omega
  unfold pack
  rw [p]
  split
  · rw [map_cons,map_nil,show 2*k-2*j = 2*(k-j) by omega]
  · have eq : [2*k-(2*j-1),2*k-2*j,2*k-(2*j+1)] =
        [2*(k-j)-1,2*(k-j),2*(k-j)+1].reverse := by
      simp
      omega
    exact (Perm.of_eq eq).trans (reverse_perm _)

theorem nodup_pack {xs : List ℤ} (h : xs.Nodup) : (xs.flatMap pack).Nodup := by
  refine nodup_flatMap.mpr ⟨fun _ _ => pack_clean _,?_⟩
  exact h.imp_of_mem fun {i j} _ _ ne _ hi hj =>
    ne ((mem_pack.mp hi).symm.trans (mem_pack.mp hj))

theorem mem_packs {xs : List ℤ} : i ∈ xs.flatMap pack ↔ origin i ∈ xs := by
  simp [mem_flatMap,mem_pack]

theorem pack_interval (lo : i % 2 = 0) (hi : j % 2 = 0) :
    ((Finset.Icc i j).toList.flatMap pack).Perm (Finset.Icc (2*i) (2*j)).toList := by
  apply (perm_ext_iff_of_nodup (nodup_pack (Finset.nodup_toList _))
    (Finset.nodup_toList _)).mpr
  intro z
  simp only [mem_packs,Finset.mem_toList,Finset.mem_Icc,origin]
  split <;> omega

theorem mem_expand : t ∈ s.expand ↔ t.high = s.high ∧ t.depth ∈ pack s.depth := by
  cases t
  simp [Slot.expand,eq_comm,and_comm]

theorem mem_expand_iff : t ∈ s.expand ↔ t.back = s := by
  cases s
  rw [mem_expand,mem_pack]
  simp [Slot.back]

theorem expand_clean (s : Slot) : s.expand.Nodup :=
  (pack_clean _).map (fun _ _ e => congrArg Slot.depth e)

theorem nodup_expand {xs : List Slot} (h : xs.Nodup) :
    (xs.flatMap Slot.expand).Nodup := by
  refine nodup_flatMap.mpr ⟨fun _ _ => expand_clean _,?_⟩
  exact h.imp_of_mem fun {i j} _ _ ne _ hi hj =>
    ne ((mem_expand_iff.mp hi).symm.trans (mem_expand_iff.mp hj))

theorem mem_expanded {xs : List Slot} : s ∈ xs.flatMap Slot.expand ↔ s.back ∈ xs := by
  simp [mem_flatMap,mem_expand_iff]

theorem Slot.expand_label (s : Slot) (even : P % 2 = 0) :
    (s.expand.map (Slot.label (2*P))).Perm (pack (s.label P)) := by
  rw [Slot.expand,map_map]
  cases h : s.high
  · simp [Slot.label,h,Function.comp_def]
  · simpa [Slot.label,h,Function.comp_def] using pack_reflect even s.depth

theorem Slot.expand_even (e : s.depth % 2 = 0) :
    s.expand = [⟨s.high,2*s.depth⟩] := by simp [Slot.expand,pack_single e]

theorem Slot.label_inj (a : 2*s.depth < P) (b : 2*t.depth < P)
    (eq : s.label P = t.label P) : s = t := by
  obtain ⟨x,i⟩ := s
  obtain ⟨y,j⟩ := t
  cases x <;> cases y <;> simp [Slot.label] at a b eq ⊢ <;> omega

#print axioms pack_interval
#print axioms Slot.expand_label
#print axioms nodup_expand

end Cut.ScaleHigh
