import Cut.MixOpenCellIds

/-!
Between two occupied cells the only incidences are the six
initial steps, replacement payments and the selected gaps.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

variable {L S x y i j k l : ℕ} {u f : ℕ → ℕ}

theorem LeftCell.pays (a : Choices L 2 S (gaps 2 S u) f)
    (w : LeftCell L S u f x i j) (z : RightCell L S y k l)
    (same : i = k) (touch : beside j l) : (x,y) ∈ paid L 2 S u f := by
  have special_bill (t) (ht : t ∈ indices L S) :
      before L 2 u t ∈ paid L 2 S u f :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (by simpa [special] using ht)))
  cases w with
  | start m =>
    cases z with
    | start n =>
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ ((launch _ m _ n).mp touch)))
    | station n => have := mem_Icc.mp n; omega
  | @billAt t m =>
    cases z with
    | @start y n =>
      have := mem_Icc.mp m
      have eq : t = 1 := by unfold back at same; omega
      subst t
      have b : ∀ y ∈ range 4, beside (wing 1) (firstR y) → y = 3 := by unfold beside; decide
      rw [b _ n touch,← spur_zero L]
      exact special_bill 1 m
    | station n =>
      rw [← same]
      exact special_bill _ m
  | @gap h m =>
    cases z with
    | start n =>
      have := mem_Icc.mp (a.good _ m).inside
      omega
    | station n =>
      rw [← same]
      exact mem_union_right _ (mem_image_of_mem (patch L f) m)

theorem LeftCell.vacant (w : LeftCell L S u f x i j)
    (m : k ∈ lenders L 2 S u f) (h : i = k) : j ≠ 13 := by
  obtain ⟨index,free⟩ := lend_good (mem_sdiff.mp m).1
  cases w with
  | start v =>
    have := firstL_range _ v
    omega
  | billAt v =>
    rw [← h] at free
    rw [wing_free free]
    decide
  | gap v =>
    exact ((mem_sdiff.mp m).2 (mem_image.mpr ⟨_,v,h⟩)).elim

theorem station_cell (a : i ≤ extent L S) : RightCell L S (spur L i) i 12 := by
  by_cases z : i = 0
  · subst i
    rw [spur_zero]
    exact .start (mem_range.mpr (by decide : 3 < 4))
  exact .station (mem_Icc.mpr ⟨by omega,a⟩)

theorem wing_beside (i : ℕ) : beside (wing i) 12 := by
  unfold wing beside
  split <;> omega

theorem paid_cells (a : Choices L 2 S (gaps 2 S u) f)
    (e : (x,y) ∈ paid L 2 S u f) :
    (y ∈ ordinary L 2 S ∧ x = supply 2 u y) ∨ ∃ i j l, LeftCell L S u f x i j ∧
      RightCell L S y i l ∧ beside j l := by
  rcases mem_union.mp e with m|m
  · rcases mem_union.mp m with t|t
    · rcases mem_union.mp t with p|p
      · obtain ⟨_,_,_,sub,_⟩ := lead_facts (.inr rfl : 2 = 0 ∨ 2 = 2)
        obtain ⟨hx,hy⟩ := mem_product.mp (sub p)
        exact .inr ⟨_,_,_,.start hx,.start hy,(launch _ hx _ hy).mpr p⟩
      obtain ⟨y,h,e⟩ := mem_image.mp p
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact .inl ⟨h,rfl⟩
    obtain ⟨i,h,e⟩ := mem_image.mp t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have low := (mem_Icc.mp (special_sub h)).2
    exact .inr ⟨_,_,_,.billAt (special_sub h),station_cell (by unfold back; omega),wing_beside _⟩
  obtain ⟨i,h,e⟩ := mem_image.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact .inr ⟨_,_,_,.gap h,.station (a.good _ h).inside,by unfold beside; decide⟩

#print axioms LeftCell.pays
#print axioms paid_cells

end Cut.MixOpen
