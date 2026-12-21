import Cut.FiberStack

/-! The two requested entries can avoid an arbitrary bounded
proportion of previously opened rows. -/

namespace Cut.Fibers
open Tiles Finset

theorem others (i : Fin 3) : ∃ j k : Fin 3,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ scale j = 1 ∧
    ∀ a : Row, a.Balanced → col i a + col j a + col k a = 0 := by
  rcases col_cases i with rfl | rfl | rfl
  · exact ⟨1,2,by decide,by decide,by decide,rfl,fun _ e => e⟩
  · refine ⟨0,2,by decide,by decide,by decide,rfl,fun a e => ?_⟩
    rw [add_comm (col 1 a)]
    exact e
  · refine ⟨0,1,by decide,by decide,by decide,rfl,fun a e => ?_⟩
    rw [add_assoc,add_comm]
    exact e

variable {m x c : ℤ}

theorem test_bound (B : Finset Row) (U : Finset ℤ) (j : Fin 3)
    {f : ℤ → ℤ} (inj : Function.Injective f) :
    (U.filter fun u => f u ∈ B.image (col j)).card ≤ B.card := by
  refine le_trans ?_ (show (B.image (col j)).card ≤ B.card from card_image_le)
  apply card_le_card_of_injOn f
  · intro u hu
    exact (mem_filter.mp hu).2
  · exact inj.injOn

theorem survive {i l : ℤ} (p : Pairs i l c m x)
    (j k : Fin 3) (B : Finset Row) (space : 2*(B.card : ℤ) ≤ budget m) :
    ∃ u, 0 ≤ u ∧ u ≤ budget m ∧ p.y u ∉ B.image (col j) ∧ p.z u ∉ B.image (col k) := by
  let U := Icc 0 (budget m)
  let Y := U.filter fun u => p.y u ∈ B.image (col j)
  let Z := U.filter fun u => p.z u ∈ B.image (col k)
  have size : U.card = (budget m + 1 - 0).toNat := Int.card_Icc _ _
  have bound : (Y∪Z).card < U.card := by
    refine lt_of_le_of_lt ((card_union_le Y Z).trans
      (Nat.add_le_add (test_bound B U j p.injy) (test_bound B U k p.injz))) ?_
    omega
  obtain ⟨u,hu,free⟩ := exists_mem_notMem_of_card_lt_card bound
  exact ⟨u,(mem_Icc.mp hu).1,(mem_Icc.mp hu).2,
    fun h => free (mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)),
    fun h => free (mem_union_right _ (mem_filter.mpr ⟨hu,h⟩))⟩

theorem horizontal {p : Style} {v : ℤ} (h : Horiz p.code v) (g : scale p.role = 1) :
    ∃ s, Slot s ∧ Assigned s p ∧ Fits s p.role v := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨v%R,?_,Or.inl ⟨e,he,?_⟩,?_⟩
  · unfold Slot R P Q
    omega
  · rw [← h]
    unfold R P Q
    omega
  · simp [Fits,Shift,g]

theorem vertical {p : Style} {v t : ℤ} (h : Vert p.code t) (e : v = scale p.role*t) :
    ∃ s, Slot s ∧ Assigned s p ∧ Fits s p.role v := by
  refine ⟨t%R,?_,Or.inr ⟨?_,?_⟩,?_⟩
  · unfold Slot R P Q
    omega
  · rw [← h.1]
    unfold R P Q
    omega
  · rintro ⟨i,hi,b,hb,h'⟩
    apply h.2
    refine ⟨i,hi,b,hb,?_⟩
    rw [← h']
    unfold R P Q
    omega
  · rw [e]
    unfold Fits Shift
    rw [Int.mul_emod,Int.mul_emod (scale p.role) (t%R),Int.emod_emod]

theorem spares {T : List Row} (big : Large m) (stock : Supply m T) :
    Spares m T := by
  intro B space i x lo hi
  obtain ⟨j,k,ij,ik,jk,hj,cycle⟩ := others i
  obtain ⟨w,hw,g⟩ := choose (by omega : m < 500*|x|) hi
  obtain ⟨n,rfl⟩ := enumerate hw
  let f (c : Fin 3) : Style := ⟨c,n,decide (0 ≤ x)⟩
  have side (c : Fin 3) : Target (f c) x := by
    by_cases h : 0 ≤ x
    · simp [Target,f,h]
    · simp [Target,f,h,le_of_not_ge h]
  obtain ⟨p⟩ := pairs x (f j).index (f k).index (mode k) big
  obtain ⟨u,hu,hu',free,free'⟩ := survive p j k B space
  obtain ⟨s,hs,as',fs⟩ := horizontal (p:=f j) (p.horizontal u) hj
  obtain ⟨v,hv,eq⟩ := p.vertical u
  obtain ⟨t,ht,at',ft⟩ := vertical (p:=f k) hv eq
  obtain ⟨near,near'⟩ := p.near u hu hu'
  obtain ⟨a,ha,ea,sa⟩ := stock.use s (f j) hs as' x _ (side j) g hi fs near
  obtain ⟨b,hb,eb,sb⟩ := stock.use t (f k) ht at' x _ (side k) g hi ft near'
  change col j a = p.y u at ea
  change col k b = p.z u at eb
  have total : x + col j a + col k b = 0 := by rw [ea,eb]; exact p.total u
  refine ⟨j,k,a,b,ha,hb,fun h => free (mem_image.mpr ⟨a,h,ea⟩),
    fun h => free' (mem_image.mpr ⟨b,h,eb⟩),?_,ij,ik,jk,total,sa,sb⟩
  rintro rfl
  have h := cycle a (stock.location a ha).1
  have e : col i a = x := by omega
  have strict := sa i
  rw [e] at strict
  unfold Large R P Q at big
  omega

end Cut.Fibers

#print axioms Cut.Fibers.spares
