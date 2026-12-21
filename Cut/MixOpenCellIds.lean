import Cut.MixOpenCells

/-!
Each indexed position determines the same depth in every use,
and conversely the depth determines a unique position. In particular
the unused wings remain available for the later menus.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

variable {L S D x y i j k l : ℕ} {u f : ℕ → ℕ}

theorem LeftCell.position (a : Choices L 2 S (gaps 2 S u) f)
    (w : LeftCell L S u f x i j) (z : LeftCell L S u f y k l)
    (h : i = k) (p : j = l) : x = y := by
  cases w with
  | start m =>
    cases z with
    | start n => exact firstL_inj m n p
    | @billAt t n =>
      have := mem_Icc.mp n
      have eq : t = 1 := by unfold back at h; omega
      rw [eq,show wing 1 = 13 by decide] at p
      have := firstL_range _ m
      omega
    | gap n =>
      have := firstL_range _ m
      omega
  | @billAt t m =>
    cases z with
    | start n =>
      have := mem_Icc.mp m
      have eq : t = 1 := by unfold back at h; omega
      rw [eq,show wing 1 = 13 by decide] at p
      have := firstL_range _ n
      omega
    | billAt n => exact congrArg (bill L 2 u) (wing_inj h p)
    | gap n =>
      have g := (a.good _ n).free
      rw [← h] at g
      rw [wing_free g] at p
      contradiction
  | gap m =>
    cases z with
    | start n =>
      have := firstL_range _ n
      omega
    | billAt n =>
      have g := (a.good _ m).free
      rw [h] at g
      rw [wing_free g] at p
      contradiction
    | gap n =>
      exact congrArg (fun h => left L h (f h)) (a.used m n h)

theorem RightCell.position (w : RightCell L S x i j) (z : RightCell L S y k l)
    (h : i = k) (p : j = l) : x = y := by
  cases w with
  | start m =>
    cases z with
    | start n => exact firstR_inj m n p
    | station n => have := mem_Icc.mp n; omega
  | station m =>
    cases z with
    | start n => have := mem_Icc.mp m; omega
    | station n => exact congrArg (spur L) h

theorem LeftCell.depth (s : Scale L 2 S D u) (a : Choices L 2 S (gaps 2 S u) f)
    (w : LeftCell L S u f x i j) (z : LeftCell L S u f y k l)
    (h : x = y) : i = k ∧ j = l := by
  cases w with
  | start m =>
    have := firstL_range _ m
    have := mem_range.mp ((lead_facts (.inr rfl : 2 = 0 ∨ 2 = 2)).2.2.1 m)
    cases z with
    | start n => exact ⟨rfl,congrArg firstL h⟩
    | billAt n => have := (s.read n).1; omega
    | gap n => have := (a.good _ n).safe; omega
  | billAt m =>
    have := (s.read m).1
    have := s.odd m
    cases z with
    | start n =>
      have := mem_range.mp ((lead_facts (.inr rfl : 2 = 0 ∨ 2 = 2)).2.2.1 n)
      omega
    | billAt n =>
      have eq := s.distinct m n h
      exact ⟨congrArg back eq,congrArg wing eq⟩
    | gap n => have := (a.good _ n).even; omega
  | gap m =>
    have := (a.good _ m).safe
    have := (a.good _ m).even
    cases z with
    | start n =>
      have := mem_range.mp ((lead_facts (.inr rfl : 2 = 0 ∨ 2 = 2)).2.2.1 n)
      omega
    | billAt n => have := s.odd n; omega
    | gap n => exact ⟨congrArg f (a.labels m n h),rfl⟩

theorem station_min (s : Scale L 2 S D u) (h : i ∈ indices L S) : 4 ≤ spur L i :=
  (s.head h).1

theorem RightCell.depth (s : Scale L 2 S D u)
    (w : RightCell L S x i j) (z : RightCell L S y k l)
    (h : x = y) : i = k ∧ j = l := by
  cases w with
  | start m =>
    have := mem_range.mp m
    cases z with
    | start n => exact ⟨rfl,congrArg firstR h⟩
    | station n => have := station_min s n; omega
  | station m =>
    have := station_min s m
    cases z with
    | start n => have := mem_range.mp n; omega
    | station n =>
      have := s.big
      exact ⟨(spur_strict (by omega : 16 ≤ L)).injective h,rfl⟩

theorem RightCell.not_ordinary (w : RightCell L S x i j) : x ∉ ordinary L 2 S := by
  intro h
  obtain ⟨z,no⟩ := mem_sdiff.mp h
  cases w with
  | start m =>
    have := (mem_Ico.mp z).1
    have := mem_range.mp m
    omega
  | station m => exact no (mem_image_of_mem _ (by simpa [special] using m))

theorem right_cells (m : x ∈ range S) :
    x ∈ ordinary L 2 S ∨ ∃ i j, RightCell L S x i j := by
  by_cases low : x < 4
  · exact .inr ⟨_,_,.start (mem_range.mpr low)⟩
  by_cases sp : x ∈ (special L 2 S).image (spur L)
  · obtain ⟨i,h,rfl⟩ := mem_image.mp sp
    exact .inr ⟨_,_,.station (special_sub h)⟩
  exact .inl (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp m⟩,sp⟩)

#print axioms LeftCell.depth
#print axioms LeftCell.position

end Cut.MixOpen
