import Cut.TilesBatch
import Mathlib.Data.Int.ModEq

/-! Restricting the matching to whole residue classes. For any column,
the entries left out are precisely the original gaps in those classes. -/

namespace Cut.Tiles

variable {h r : ℕ} {a : Row}

theorem tile_congruence (div : r ∣ h) (u : Tile) :
    (tileRow h r u).x ≡ u.2 [ZMOD r] ∧ (tileRow h r u).y ≡ u.2 [ZMOD r] ∧
      (tileRow h r u).z ≡ -2*(u.2 : ℤ) [ZMOD r] := by
  have H : (h : ℤ) ≡ 0 [ZMOD r] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast div)
  have D : (offset r u.1 : ℤ) ≡ 0 [ZMOD r] := by
    unfold offset
    split
    · exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    · exact Int.ModEq.rfl
  refine ⟨?_,?_,?_⟩
  · simpa only [tileRow,mul_zero,zero_add] using
      (H.mul_left (left u.1)).add_right (u.2 : ℤ)
  · simpa only [tileRow,mul_zero,zero_add,add_zero] using
      (H.mul_left (right u.1)).add (D.add_left (u.2 : ℤ))
  · simpa only [tileRow,mul_zero,zero_add,add_zero,neg_mul] using
      (((H.mul_left 2).mul_left (half u.1)).add (D.add_left (2*(u.2 : ℤ)))).neg

theorem expand_congruence (div : r ∣ h) (b : Fin 7) (a : Row) (c : Fin 3) :
    col c (expand h b a) ≡ col c (turn b a) [ZMOD r] := by
  have H : (h : ℤ) ≡ 0 [ZMOD r] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast div)
  rw [expand_col]
  simpa only [mul_zero,zero_add] using
    ((H.mul_left 16).mul_left (col c (base b))).add_right (col c (turn b a))

theorem matching_congruence (div : r ∣ h) (ha : a ∈ matching h r) :
    ∃ b t, ∀ c, col c a ≡ col c (turn b ⟨t,t,-2*t⟩) [ZMOD r] := by
  obtain ⟨b,u,_,rfl⟩ := mem_matching.mp ha
  obtain ⟨hx,hy,hz⟩ := tile_congruence div u
  refine ⟨b,u.2,fun c => (expand_congruence div b _ c).trans ?_⟩
  obtain ⟨d,e⟩ := turn_col b c
  rw [e,e]
  rcases col_cases d with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

structure Stable (r : ℕ) (P : ℤ → Prop) : Prop where
  congr : ∀ {x y : ℤ}, x ≡ y [ZMOD r] → (P x ↔ P y)
  double : ∀ x : ℤ, P (-2*x) ↔ P x

variable {P : ℤ → Prop}

theorem stable_residues (D : Finset ℤ)
    (inv : ∀ t : ℤ, (-2*t) % (r : ℤ) ∈ D ↔ t % (r : ℤ) ∈ D) :
    Stable r (fun x => x % (r : ℤ) ∈ D) := by
  refine ⟨fun {_ _} e => ?_,inv⟩
  rw [e.eq]

theorem Stable.column (s : Stable r P) (div : r ∣ h) (ha : a ∈ matching h r) (c : Fin 3) :
    P a.x ↔ P (col c a) := by
  obtain ⟨b,t,he⟩ := matching_congruence div ha
  have eq (d : Fin 3) : P (col d a) ↔ P t := by
    rw [s.congr (he d)]
    obtain ⟨i,e⟩ := turn_col b d
    rw [e]
    rcases col_cases i with rfl | rfl | rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact s.double t
  exact (eq 0).trans (eq c).symm

variable [DecidablePred P]

noncomputable def selected (h r : ℕ) (P : ℤ → Prop) [DecidablePred P] :=
  (matching h r).filter (fun a => P a.x)

theorem mem_selected :
    a ∈ selected h r P ↔ a ∈ matching h r ∧ P a.x := by simp [selected]

theorem selected_col (s : Stable r P) (div : r ∣ h) (c : Fin 3) {t : ℤ} :
    t ∈ (selected h r P).map (col c) ↔ t ∈ (matching h r).map (col c) ∧ P t := by
  constructor
  · intro hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨ha,hx⟩ := mem_selected.mp ha
    exact ⟨List.mem_map.mpr ⟨_,ha,rfl⟩,(s.column div ha c).mp hx⟩
  · rintro ⟨hm,hp⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨_,mem_selected.mpr ⟨ha,(s.column div ha c).mpr hp⟩,rfl⟩

theorem selected_distinct (hr : r % 2 = 1) :
    Distinct (selected h r P) :=
  fun c => (matching_nodup hr c).sublist ((List.filter_sublist ..).map (col c))

theorem selected_gaps (s : Stable r P) (div : r ∣ h) (c : Fin 3) :
    (window h).filter P \ ((selected h r P).map (col c)).toFinset =
      (window h \ ((matching h r).map (col c)).toFinset).filter P := by
  ext t
  simp only [Finset.mem_sdiff,Finset.mem_filter,List.mem_toFinset,selected_col s div]
  exact ⟨fun u => ⟨⟨u.1.1,fun v => u.2 ⟨v,u.1.2⟩⟩,u.1.2⟩,
    fun u => ⟨⟨u.1.1,u.2⟩,fun v => u.1.2 v.1⟩⟩

theorem selected_gap_bound (s : Stable r P) (div : r ∣ h) (hr : r % 2 = 1)
    (hh : 0 < h) (c : Fin 3) :
    ((window h).filter P \ ((selected h r P).map (col c)).toFinset).card ≤ 56*r+7 := by
  rw [selected_gaps s div,← matching_gaps hr (Nat.le_of_dvd hh div) c]
  exact Finset.card_filter_le _ _

theorem selected_packet (s : Stable r P) (div : r ∣ h) (c : Fin 3)
    {t : ℤ} (ht : |t| < (h : ℤ)) (hp : P t) : packet h c t ∈ selected h r P := by
  have ha := packet_mem r c ht
  exact mem_selected.mpr ⟨ha,(s.column div ha c).mpr (by rwa [packet_col])⟩

theorem selected_release (s : Stable r P) (div : r ∣ h) {Q : List Row} (hd : Distinct Q)
    (hc : ∀ a ∈ Q, Central h a) (hz : ∀ a ∈ Q, a.Balanced)
    (hp : ∀ a ∈ Q, ∀ c, P (col c a)) :
    ∃ R : List Row, (∀ a ∈ R, a.Balanced) ∧
      ∀ c, ((selected h r P).map (col c)).Perm ((Q ++ R).map (col c)) := by
  obtain ⟨T,_,hb,he⟩ := release (L := selected h r P)
    (fun _ ha => matching_total (mem_selected.mp ha).1) hd hc hz
    (fun a ha c => selected_packet s div c (hc a ha c) (hp a ha c))
  exact ⟨_,hb,he⟩

#print axioms matching_congruence
#print axioms selected_distinct
#print axioms selected_gap_bound
#print axioms selected_release

end Cut.Tiles
