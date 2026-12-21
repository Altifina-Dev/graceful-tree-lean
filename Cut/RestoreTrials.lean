import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
Trial selection for the signed coordinates of Section 11.
All free operations use subfamilies of the same twelve affine forms.
Their signed multiples protect both possible halvings.
-/

namespace Cut.Restore.Signed
open Finset

abbrev Form := ℤ × ℤ
def eval (u : Form) (s : ℤ) := u.1 + u.2 * s
def scale (k : ℤ) (u : Form) : Form := (k * u.1, k * u.2)

private lemma one_trial (T : Finset ℤ) (u v : Form) :
    (T.filter fun s => u ≠ v ∧ eval u s = eval v s).card ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨_, ne, h₁⟩ := mem_filter.mp hs
  obtain ⟨_, _, h₂⟩ := mem_filter.mp ht
  unfold eval at h₁ h₂
  have diff : u.2 ≠ v.2 := by
    intro e
    rw [e] at h₁
    exact ne (Prod.ext (by omega) e)
  apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
  rw [sub_mul, sub_mul]
  omega

private theorem simultaneous (T : Finset ℤ) (F : Finset Form) (B : Finset ℤ)
    (slope : ∀ u ∈ F, u.2 ≠ 0) (room : F.card * (F.card + B.card) < T.card) :
    ∃ s ∈ T, Set.InjOn (fun u => eval u s) ↑F ∧ ∀ u ∈ F, eval u s ∉ B := by
  let G := F ∪ B.image fun b => (b, (0 : ℤ))
  let bad (z : Form × Form) := T.filter fun s => z.1 ≠ z.2 ∧ eval z.1 s = eval z.2 s
  have cap : G.card ≤ F.card + B.card :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  have size : ((F ×ˢ G).biUnion bad).card < T.card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul _ _ 1 (fun z _ => one_trial T z.1 z.2))
    rw [card_product, Nat.mul_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cap) room
  obtain ⟨s, hs, free⟩ := exists_mem_notMem_of_card_lt_card size
  have valid (u : Form) (hu : u ∈ F) (v : Form) (hv : v ∈ G)
      (e : eval u s = eval v s) : u = v := by
    by_contra ne
    exact free (mem_biUnion.mpr ⟨(u,v), mem_product.mpr ⟨hu, hv⟩, mem_filter.mpr ⟨hs, ne, e⟩⟩)
  refine ⟨s, hs, fun u hu v hv => valid u hu v (mem_union_left _ hv), ?_⟩
  intro u hu hb
  have e := valid u hu (eval u s, 0) (mem_union_right _ (mem_image.mpr ⟨_, hb, rfl⟩))
    (by simp [eval])
  exact slope u hu (congrArg Prod.snd e)

def family (p q : ℤ) : Finset Form :=
  {(0,1), (0,3), (0,5), (0,7),
   (p,-1), (p,-2), (p,-9), (p,-16),
   (q,-3), (q,-6), (q,-11), (q,-16)}

def signs : Finset ℤ := {-4, -2, -1, 1, 2, 4}
def factors : Finset ℤ := {1, 2, 4}

theorem mem_family {u : Form} {p q : ℤ} :
    u ∈ family p q ↔
    (u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = 3 ∨ u.2 = 5 ∨ u.2 = 7)) ∨
    (u.1 = p ∧ (u.2 = -1 ∨ u.2 = -2 ∨ u.2 = -9 ∨ u.2 = -16)) ∨
    (u.1 = q ∧ (u.2 = -3 ∨ u.2 = -6 ∨ u.2 = -11 ∨ u.2 = -16)) := by
  obtain ⟨c, m⟩ := u
  simp only [family, mem_insert, mem_singleton, Prod.mk.injEq, and_or_left, or_assoc]

private lemma family_size (p q : ℤ) : (family p q).card ≤ 12 := by
  let L : List Form := [(0,1), (0,3), (0,5), (0,7),
    (p,-1), (p,-2), (p,-9), (p,-16), (q,-3), (q,-6), (q,-11), (q,-16)]
  have h : family p q = L.toFinset := by simp [L, family]
  rw [h]
  exact L.toFinset_card_le

private lemma sign_ne {k : ℤ} (h : k ∈ signs) : k ≠ 0 := by
  simp [signs] at h
  omega

private lemma slope_ne {u : Form} {p q : ℤ} (h : u ∈ family p q) : u.2 ≠ 0 := by
  rw [mem_family] at h
  omega

private lemma odd_scale {k l i j : ℤ} (hk : k ∈ signs) (hl : l ∈ signs)
    (hi : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7)
    (hj : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7)
    (h : k * i = l * j) : k = l := by
  simp only [signs, mem_insert, mem_singleton] at hk hl
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> omega

private lemma cross_scale {k l i j : ℤ} (hk : k ∈ signs) (hl : l ∈ signs)
    (hi : i = -1 ∨ i = -2 ∨ i = -9 ∨ i = -16)
    (hj : j = -3 ∨ j = -6 ∨ j = -11 ∨ j = -16)
    (h : k * i = l * j) : k = l := by
  simp only [signs, mem_insert, mem_singleton] at hk hl
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> omega

private lemma unique_scale {p q k l : ℤ} {u v : Form} (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : u ∈ family p q) (hv : v ∈ family p q) (hk : k ∈ signs) (hl : l ∈ signs)
    (h : scale k u = scale l v) : u = v ∧ k = l := by
  have hk' := sign_ne hk
  have hl' := sign_ne hl
  obtain ⟨hc, hm⟩ := Prod.mk.inj h
  have eq : k = l := by
    rw [mem_family] at hu hv
    rcases hu with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases hv with ⟨c,d⟩ | ⟨c,d⟩ | ⟨c,d⟩ <;> rw [a,c] at hc
    · exact odd_scale hk hl b d hm
    · exact (mul_ne_zero hl' hp (hc.symm.trans (mul_zero _))).elim
    · exact (mul_ne_zero hl' hq (hc.symm.trans (mul_zero _))).elim
    · exact (mul_ne_zero hk' hp (hc.trans (mul_zero _))).elim
    · exact mul_right_cancel₀ hp hc
    · exact cross_scale hk hl b d hm
    · exact (mul_ne_zero hk' hq (hc.trans (mul_zero _))).elim
    · exact (cross_scale hl hk d b hm.symm).symm
    · exact mul_right_cancel₀ hq hc
  subst l
  exact ⟨Prod.ext (mul_left_cancel₀ hk' hc) (mul_left_cancel₀ hk' hm), rfl⟩

def mag (s : ℤ) := (s.natAbs : ℤ)

/-- Every chosen free modulus also reserves its possible half and quarter.
Store the three marks after multiplication by four to keep them integral. -/
structure Safe (p q s : ℤ) (B : Finset ℤ) : Prop where
  disjoint : ∀ u ∈ family p q, ∀ k ∈ factors, k * mag (eval u s) ∉ B
  distinct : ∀ u ∈ family p q, ∀ v ∈ family p q, ∀ k ∈ factors, ∀ l ∈ factors,
    k * mag (eval u s) = l * mag (eval v s) → u = v ∧ k = l

private theorem signed_mark {u : Form} {k : ℤ} (s : ℤ) (hk : k ∈ factors) :
    ∃ c ∈ signs, eval (scale c u) s = k * mag (eval u s) ∧ mag c = k := by
  have pos : 0 < k := by simp [factors] at hk; omega
  by_cases h : 0 ≤ eval u s
  · refine ⟨k, ?_, ?_, by unfold mag; omega⟩
    · simp [factors] at hk
      simp [signs]
      omega
    · rw [show mag (eval u s) = eval u s by unfold mag; omega]
      unfold eval scale
      dsimp
      ring
  · refine ⟨-k, ?_, ?_, by unfold mag; omega⟩
    · simp [factors] at hk
      simp [signs]
      omega
    · rw [show mag (eval u s) = -eval u s by unfold mag; omega]
      unfold eval scale
      dsimp
      ring

private theorem joint {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (T B : Finset ℤ) (room : 72 * (72 + B.card) < T.card) :
    ∃ s ∈ T, Safe p q s B := by
  let F := (signs ×ˢ family p q).image fun z => scale z.1 z.2
  have size : F.card ≤ 72 := by
    apply card_image_le.trans
    rw [card_product, show signs.card = 6 by decide]
    have := family_size p q
    omega
  have nonzero (v : Form) (hv : v ∈ F) : v.2 ≠ 0 := by
    obtain ⟨⟨k,u⟩, h, rfl⟩ := mem_image.mp hv
    obtain ⟨hk, hu⟩ := mem_product.mp h
    exact mul_ne_zero (sign_ne hk) (slope_ne hu)
  have mem (k : ℤ) (hk : k ∈ signs) (u : Form) (hu : u ∈ family p q) :
      scale k u ∈ F := mem_image.mpr ⟨(k,u), mem_product.mpr ⟨hk,hu⟩, rfl⟩
  obtain ⟨s, hs, inj, free⟩ := simultaneous T F B nonzero
    ((Nat.mul_le_mul size (Nat.add_le_add_right size B.card)).trans_lt room)
  refine ⟨s, hs, ?_, ?_⟩
  · intro u hu k hk
    obtain ⟨c, hc, e, _⟩ := signed_mark (u := u) s hk
    rw [← e]
    exact free _ (mem c hc u hu)
  · intro u hu v hv k hk l hl eq
    obtain ⟨c, hc, e, ec⟩ := signed_mark (u := u) s hk
    obtain ⟨d, hd, f, ed⟩ := signed_mark (u := v) s hl
    have he := inj (mem c hc u hu) (mem d hd v hv) (e.trans (eq.trans f.symm))
    obtain ⟨huv, rfl⟩ := unique_scale hp hq hu hv hc hd he
    exact ⟨huv, ec.symm.trans ed⟩

def ceiling (n I : ℕ) : ℤ := 10000000 * ((n : ℤ) + I + 1)

/-- A signed multiple of four always exists. The blocked list can include
the three marks of every earlier free modulus, the forbidden depths and all
small moduli. -/
theorem trial {p q : ℤ} {n I : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (B : Finset ℤ) (bound : B.card ≤ 3 * n + 5 * I + 1) :
    ∃ s, (4 : ℤ) ∣ s ∧ 0 < mag s ∧ 64 * mag s ≤ ceiling n I ∧
      (0 < p ↔ 0 < s) ∧ Safe p q s B := by
  let f (i : ℕ) : ℤ := if 0 < p then 4 * (i + 1 : ℤ) else -4 * (i + 1 : ℤ)
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    split at h <;> omega
  let T := (range ((ceiling n I).toNat / 256)).image f
  have size : 72 * (72 + B.card) < T.card := by
    unfold T
    rw [card_image_of_injective _ hf, card_range]
    unfold ceiling
    omega
  obtain ⟨s, hs, safe⟩ := joint hp hq T B size
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  rw [mem_range] at hi
  refine ⟨_, ?_, ?_, ?_, ?_, safe⟩ <;> unfold f <;>
    simp only [mag, ceiling] at * <;> split <;> omega

#print axioms trial

end Cut.Restore.Signed
