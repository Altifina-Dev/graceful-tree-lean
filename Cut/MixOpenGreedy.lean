import Cut.MixSupplyPathCover

/-!
Site labels lie on a fixed grid. At most two neighbors are present
when a site is inserted. Excluding their midpoint and translates of
the earlier lengths keeps all new lengths distinct.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

def stride (L : ℕ) : ℤ := (L : ℤ)^3

theorem stride_pos {L : ℕ} (h : 0 < L) : 0 < stride L := by
  unfold stride
  positivity

def fee (T : Tree) (p : T.V → ℤ) (x : T.V) := |p x - p (T.R.parent x)|

structure Grid (T : Tree) (L : ℕ) (H : Finset T.V) (p : T.V → ℤ) : Prop where
  range : ∀ x ∈ H, 0 ≤ p x ∧ p x ≤ (5 * H.card : ℤ) * stride L ∧ stride L ∣ p x
  labels : Set.InjOn p H
  lengths : Set.InjOn (fee T p) (arcs T.R H)

structure Sites (T : Tree) (L : ℕ) (H : Finset T.V) (p : T.V → ℤ) : Prop
    extends Grid T L H p where
  closed : Closed T.R H
  zero : ∃ v ∈ H, p v = 0

theorem avoid {L n : ℕ} (l : 0 < L) (A : Finset ℤ) (few : A.card ≤ n) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ (n : ℤ)*stride L ∧ stride L ∣ z ∧ z ∉ A := by
  let f (i : ℕ) := (i : ℤ)*stride L
  have pos := stride_pos l
  have inj : Function.Injective f := by
    intro i j e
    exact Int.ofNat_injective (mul_right_cancel₀ pos.ne' e)
  have no : ¬ (range (n+1)).image f ⊆ A := by
    intro h
    have := card_le_card h
    rw [card_image_of_injective _ inj,card_range] at this
    omega
  obtain ⟨z,hz,g⟩ := not_subset.mp no
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have cmp : (i : ℤ) ≤ n := by have := mem_range.mp hi; omega
  exact ⟨_,mul_nonneg (by omega) pos.le,mul_le_mul_of_nonneg_right cmp pos.le,
    dvd_mul_left _ _,g⟩

theorem unused {L n : ℕ} (l : 0 < L) (A B D : Finset ℤ)
    (a : A.card ≤ n) (b : B.card ≤ 2) (d : D.card ≤ n) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ (5*(n : ℤ)+4)*stride L ∧ stride L ∣ z ∧ z ∉ A ∧
      (∀ y ∈ B, |z-y| ∉ D) ∧ Set.InjOn (fun y => |z-y|) B := by
  let E := B ×ˢ D
  let F := B ×ˢ B
  let P := E.image (fun w => w.1+w.2)
  let N := E.image (fun w => w.1-w.2)
  let C := F.image (fun w => (w.1+w.2)/2)
  have e : E.card ≤ 2*n := (card_product _ _).le.trans (Nat.mul_le_mul b d)
  have f : F.card ≤ 4 := (card_product _ _).le.trans (Nat.mul_le_mul b b)
  have small : (A ∪ P ∪ N ∪ C).card ≤ 5*n+4 := by
    have hp : P.card ≤ 2*n := card_image_le.trans e
    have hn : N.card ≤ 2*n := card_image_le.trans e
    have hc : C.card ≤ 4 := card_image_le.trans f
    have := card_union_le A P
    have := card_union_le (A ∪ P) N
    have := card_union_le (A ∪ P ∪ N) C
    omega
  obtain ⟨z,pos,bd,div,no⟩ := avoid l _ small
  rw [mem_union,mem_union,mem_union] at no
  push Not at no
  refine ⟨z,pos,by simpa using bd,div,no.1.1.1,?_,?_⟩
  · intro y hy fee
    have m : (y,|z-y|) ∈ E := mem_product.mpr ⟨hy,fee⟩
    by_cases h : 0 ≤ z-y
    · exact no.1.1.2 (mem_image.mpr ⟨_,m,by dsimp; rw [abs_of_nonneg h]; omega⟩)
    exact no.1.2 (mem_image.mpr ⟨_,m,by dsimp; rw [abs_of_neg (by omega : z-y < 0)]; omega⟩)
  intro x hx y hy eq
  change |z-x| = |z-y| at eq
  rcases abs_eq_abs.mp eq with h|h
  · omega
  exact (no.2 (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,by dsimp; omega⟩)).elim

#print axioms unused

end Cut.MixOpen
