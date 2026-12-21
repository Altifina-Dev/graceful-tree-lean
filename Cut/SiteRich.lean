import Cut.SiteColor
import Cut.SiteSupply

/-!
The useful supply has a lower bound proportional to the order n
of the pruned tree. Every individual weight has an upper bound
on this same scale. Only the sites contribute to either list.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*} {S : Finset V} {χ : V → Bool} {d : Bool}
    {t w : V → ℕ} {C K n : ℕ}

structure Rich (S : Finset V) (χ : V → Bool) (d : Bool) (t w : V → ℕ)
    (C K n : ℕ) : Prop where
  pos : 1 ≤ n
  many : S.card ≤ 2*(side S χ d).card
  large : ∀ v ∈ S, K ≤ t v
  outside : ∀ v ∉ S, t v = 0
  small : ∀ v, w v ≤ t v
  bound : ∀ v, w v ≤ 100*Root.Λ*n
  total : C*n ≤ ∑ v ∈ side S χ d, w v

namespace Rich
variable (h : Rich S χ d t w C K n)
include h

theorem count {l : ℕ} (size : l*(100*Root.Λ) ≤ C) :
    l ≤ (side S χ d).card := by
  have hh := sum_le_card_nsmul (side S χ d) w (100*Root.Λ*n) (fun v _ => h.bound v)
  rw [smul_eq_mul,← mul_assoc] at hh
  have e := (Nat.mul_le_mul_right n size).trans (h.total.trans hh)
  have f := Nat.le_of_mul_le_mul_right e h.pos
  exact Nat.le_of_mul_le_mul_right f (by decide)

theorem weight : C*n ≤ ∑ v ∈ S, t v := by
  refine h.total.trans ((sum_le_sum (g := t) (fun v _ => h.small v)).trans ?_)
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem restrict {U : Finset V} (sub : S ⊆ U) :
    Rich (S.subtype (· ∈ U)) (fun v => χ v.val) d
      (fun v => t v.val) (fun v => w v.val) C K n := by
  let B := S.subtype (· ∈ U)
  have inject (D : Finset U) : Set.InjOn Subtype.val (D : Set U) :=
    fun _ _ _ _ e => Subtype.ext e
  have eq : B.image Subtype.val = S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      simpa [B] using hv
    intro hx
    exact mem_image.mpr ⟨⟨x,sub hx⟩,by simpa [B] using hx,rfl⟩
  let A := side B (fun v => χ v.val) d
  have eq' : A.image Subtype.val = side S χ d := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      simpa [A,B,side] using hv
    intro hx
    exact mem_image.mpr ⟨⟨x,sub (side_mem.mp hx).1⟩,by simpa [A,B,side] using hx,rfl⟩
  refine ⟨h.pos,?_,fun v hv => h.large _ (by simpa using hv),
    fun v hv => h.outside _ (by simpa using hv),fun v => h.small _,fun v => h.bound _,?_⟩
  · have a := (card_image_of_injOn (inject B)).symm.trans (congrArg Finset.card eq)
    have b := (card_image_of_injOn (inject A)).symm.trans (congrArg Finset.card eq')
    change B.card ≤ 2*A.card
    rw [a,b]
    exact h.many
  have hsum := h.total
  rw [← eq',sum_image (inject A)] at hsum
  exact hsum

end Rich
end Cut.Piles
