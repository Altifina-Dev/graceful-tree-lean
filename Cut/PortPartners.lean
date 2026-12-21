import Cut.PortTriangleRelease

/-! Complete a single prescribed entry. The two partners come from signed
translates of the same scalar. Both avoid the forbidden entries and both
remain inside the radius for triangle requests. -/

namespace Cut.Fibers
open Finset Rotation Rotation.Point Rotation.Fresh

variable {K x : ℤ}

private theorem midpoint (hk : 10^10 ≤ K) (hx : |x| ≤ K) {t : ℤ} (ht : Within (K/10) t) :
    |(-x)/2 + t| ≤ K ∧ |-x - (-x)/2 - t| ≤ K := by
  simp only [abs_eq_max_neg,Within] at hx ht ⊢
  omega

theorem partners (hk : 10^10 ≤ K) (hx : |x| ≤ K) (S : Finset ℤ)
    (small : (S.card : ℤ) ≤ K/10000) :
    ∃ y z, x+y+z = 0 ∧ (|y| ≤ K ∧ Clear y ∧ y ∉ S) ∧ (|z| ≤ K ∧ Clear z ∧ z ∉ S) := by
  let e : Edge := (q,p)
  let a := (-x)/2
  let b := -x-a
  let C : Finset Test := {(e,a,1),(e,b,-1)}
  have cap : C.card ≤ 24 := by
    apply (card_insert_le _ _).trans
    rw [card_singleton]
    decide
  have tests (w : Test) (hw : w ∈ C) : w.1 ∈ [e] ∧ (w.2.2 = 1 ∨ w.2.2 = -1) ∧
      ∀ t, Within (K/10) t → Within (6*K) (w.2.1 + w.2.2*t) := by
    simp only [C,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · refine ⟨List.mem_cons_self, Or.inl rfl, ?_⟩
      intro t ht
      have h := (midpoint hk hx ht).1
      simp only [abs_eq_max_neg,Within,a] at h ⊢
      omega
    · refine ⟨List.mem_cons_self, Or.inr rfl, ?_⟩
      intro t ht
      have h := (midpoint hk hx ht).2
      simp only [abs_eq_max_neg,Within,b,a] at h ⊢
      omega
  obtain ⟨T, size, good⟩ := port_space (s := 0) (orbit P) (orbit Q) (fun _ => S)
    (orbit_card _) (orbit_card _) (fun _ => small) hk (by omega) [e] C cap tests
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨within,ok⟩ := good t ht
  have left := ok (e,a,1) (by simp [C])
  have right := ok (e,b,-1) (by simp [C])
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at left right
  have h := midpoint hk hx within
  exact ⟨a+t,b-t,by unfold b; omega,⟨h.1,⟨left.2.1,left.2.2.1⟩,left.2.2.2⟩,
    h.2,⟨right.2.1,right.2.2.1⟩,right.2.2.2⟩

private def place (i : Fin 3) (x y z : ℤ) : Tiles.Row :=
  match i.val with
  | 0 => ⟨x,y,z⟩
  | 1 => ⟨z,x,y⟩
  | _ => ⟨y,z,x⟩

private theorem place_main (i : Fin 3) (x y z : ℤ) : Tiles.col i (place i x y z) = x := by
  rcases Tiles.col_cases i with rfl | rfl | rfl <;> rfl

private theorem place_other {i c : Fin 3} (ne : i ≠ c) (x y z : ℤ) :
    Tiles.col c (place i x y z) = y ∨ Tiles.col c (place i x y z) = z := by
  rcases Tiles.col_cases i with rfl | rfl | rfl <;>
    rcases Tiles.col_cases c with rfl | rfl | rfl <;> first | contradiction | left; rfl | right; rfl

private theorem place_sum (i : Fin 3) {x y z : ℤ} (eq : x+y+z = 0) :
    (place i x y z).Balanced := by
  rcases Tiles.col_cases i with rfl | rfl | rfl
  · exact eq
  · change z+x+y = 0
    omega
  · change y+z+x = 0
    omega

theorem new_row (i : Fin 3) (hk : 10^10 ≤ K) (hx : |x| ≤ K)
    {damaged : Fin 3 → Finset ℤ} {req : Fin 3 → List ℤ}
    (hd : ∀ c, ((damaged c).card : ℤ) ≤ K/1000000)
    (short : ∀ c, ((req c).length : ℤ) ≤ K/1000000) :
    ∃ a : Tiles.Row, a.Balanced ∧ Tiles.col i a = x ∧
      ∀ c, i ≠ c → |Tiles.col c a| ≤ K ∧ Clear (Tiles.col c a) ∧
        Tiles.col c a ∉ damaged c ∧ Tiles.col c a ∉ req c := by
  let D (c : Fin 3) := damaged c ∪ (req c).toFinset
  let S := D 0 ∪ D 1 ∪ D 2
  have one (c) : ((D c).card : ℤ) ≤ 2 * (K/1000000) := by
    have := (card_union_le (damaged c) (req c).toFinset).trans
      (Nat.add_le_add (le_refl _) (req c).toFinset_card_le)
    have := hd c
    have := short c
    unfold D
    omega
  have small : (S.card : ℤ) ≤ K/10000 := by
    have := (card_union_le (D 0 ∪ D 1) (D 2)).trans (Nat.add_le_add
      (card_union_le _ _) (le_refl _))
    have := one 0
    have := one 1
    have := one 2
    unfold S
    omega
  obtain ⟨y,z,eq,hy,hz⟩ := partners hk hx S small
  refine ⟨_, place_sum i eq, place_main i x y z, ?_⟩
  intro c ne
  have sub : D c ⊆ S := by
    rcases Tiles.col_cases c with rfl | rfl | rfl
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  have h : |Tiles.col c (place i x y z)| ≤ K ∧ Clear (Tiles.col c (place i x y z)) ∧
      Tiles.col c (place i x y z) ∉ S := by
    rcases place_other ne x y z with e | e
    · rwa [e]
    · rwa [e]
  exact ⟨h.1,h.2.1,fun u => h.2.2 (sub (mem_union_left _ u)),
    fun u => h.2.2 (sub (mem_union_right _ (List.mem_toFinset.mpr u)))⟩

#print axioms partners
#print axioms new_row

end Cut.Fibers
