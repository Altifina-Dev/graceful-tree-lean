import Cut.HeavyLevels

/-!
The quota at each group works against every allowed history of
closures. A single choice of the supply constant pays an arbitrary
fixed multiple of the order of the uncompressed tree.
-/

namespace Cut.Heavy

open G57 Piles ScaleHigh Finset
open scoped Classical

def stride : ℕ := 10^46

def need (D : ℕ) := stride * (100 * Root.Λ) + 11 + 12 * (14 * (100 * Root.Λ) + stride * D)

variable {V : Type*} {A : Finset V} {t w : V → ℕ} {S : ℤ} {D B C K u G j : ℕ}

def Supply (A : Finset V) (t : V → ℕ) (G n : ℕ) :=
  ∃ c : ℕ → ℕ, n ≤ ∑ j ∈ range G, c j ∧
    ∀ j < G, ∀ H : Finset V, H.card ≤ 6 + 16*j →
      ∀ {α : Type} [Fintype α], Fintype.card α = 8 →
        ∃ f : α ↪ V, ∀ i, f i ∈ A ∧ f i ∉ H ∧ 12*c j ≤ t (f i)

theorem eight (many : 14 + 16*j ≤ A.card)
    (low : ∀ z, w z ≤ t z) {H : Finset V} (limit : H.card ≤ 6 + 16*j)
    {α : Type} [Fintype α] (size : Fintype.card α = 8) :
    ∃ f : α ↪ V, ∀ i, f i ∈ A ∧ f i ∉ H ∧ 12*quota A w B j ≤ t (f i) := by
  let U := available A w (quota A w B j)
  have large : 14 + 16*j ≤ U.card := enough many
  have count : Fintype.card α ≤ Fintype.card ↥(U \ H) := by
    have := le_card_sdiff H U
    rw [size,Fintype.card_coe]
    omega

  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le count
  refine ⟨⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩,?_⟩
  intro i
  obtain ⟨inU,out⟩ := mem_sdiff.mp (f i).property
  obtain ⟨inside,big⟩ := mem_filter.mp inU
  exact ⟨inside,out,big.trans (low _)⟩

theorem sufficient (room : 14 + 16*G ≤ A.card)
    (limit : A.card ≤ stride*G) (size : A.card ≤ u) (low : ∀ z, w z ≤ t z)
    (bound : ∀ z, w z ≤ 100 * Root.Λ * u) (total : C*u ≤ ∑ z ∈ A, w z)
    (paid : need D ≤ C) : Supply A t G (D*u) := by
  let B := 100 * Root.Λ * u
  refine ⟨quota A w B,?_,?_⟩
  · have cmp := total.trans (weight_bound (B := B) (fun v _ => bound v))
    have top := levels (w := w) (B := B) limit (by decide)
    have lower : (11 + 12 * (14 * (100 * Root.Λ) + stride * D))*u ≤ C*u := by
      unfold need at paid
      rw [add_assoc] at paid
      exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans paid)
    rw [add_mul,mul_assoc,add_mul,mul_assoc 14,mul_assoc stride] at lower
    change 11*u + 12*(14*B + stride*(D*u)) ≤ C*u at lower
    apply Nat.le_of_mul_le_mul_left _ (show 0 < stride by decide)
    omega
  · intro j hj H cap α inst card
    exact eight (by omega) low cap card

variable {χ : V → Bool} {d : Bool}

theorem scale (p : Rich A χ d t w C K u) (big : need D ≤ C)
    (chosen : Chosen A.card S) :
    2000000000000 ≤ mu S ∧
    14 + 16*(groups S).toNat ≤ (side A χ d).card ∧ A.card ≤ stride*(groups S).toNat := by
  have count := p.count (l := stride) ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans big))
  have sub : (side A χ d).card ≤ A.card := card_le_card (filter_subset _ _)
  have lower := chosen.mu_lower
  have upper := chosen.mu_upper
  have many := p.many
  unfold groups stride radix at *
  norm_num at lower upper
  omega

theorem supply {χ : V → Bool} {d : Bool} (p : Rich A χ d t w C K u)
    (order : A.card ≤ u) (chosen : Chosen A.card S) (big : need D ≤ C) :
    Supply (side A χ d) t (groups S).toNat (D*u) := by
  obtain ⟨_,lo,hi⟩ := scale p big chosen
  have sub : (side A χ d).card ≤ A.card := card_le_card (filter_subset _ _)
  exact sufficient lo (sub.trans hi) (sub.trans order) p.small p.bound p.total big

theorem supply_small [Fintype V] {T : Rooting V} {v x : V}
    (p : Small T v x A χ t w C K u) (chosen : Chosen A.card S) (big : need D ≤ C) :
    Supply (side A χ (χ T.root)) t (groups S).toNat (D*u) :=
  supply p.toRich ((card_le_univ A).trans p.order) chosen big

#print axioms supply_small

end Cut.Heavy
