import Cut.RestoreTrials

/-!
Reservations for a free coordinate and both possible halves.
A batch needs its actual number of vertices in the budget. The unused
affine forms are tested but need no reservations in later batches.
-/

namespace Cut.Restore.Signed
open Finset

def marks (P : Finset ℤ) := (P ×ˢ factors).image fun t => t.2 * mag t.1

def avoid (P F : Finset ℤ) (I : ℕ) :=
  marks P ∪ F.image (fun i => 4 * i) ∪ Icc 0 (4 * (I : ℤ))

variable {n I : ℕ} {P F : Finset ℤ} {p q s : ℤ}

private theorem marks_size (P : Finset ℤ) : (marks P).card ≤ 3 * P.card := by
  apply card_image_le.trans
  rw [card_product, show factors.card = 3 by decide, Nat.mul_comm]

private theorem avoid_size (hp : P.card ≤ n) (hf : F.card ≤ I) :
    (avoid P F I).card ≤ 3 * n + 5 * I + 1 := by
  unfold avoid
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) le_rfl).trans
  apply (Nat.add_le_add (Nat.add_le_add (marks_size _) card_image_le) le_rfl).trans
  rw [Int.card_Icc]
  omega

theorem member_mark {x k : ℤ} (hx : x ∈ P) (hk : k ∈ factors) : k * mag x ∈ marks P :=
  mem_image.mpr ⟨(x, k), mem_product.mpr ⟨hx, hk⟩, rfl⟩

/-- All future values formed at an event must be legal new depths. -/
structure Clean (P F : Finset ℤ) (n I : ℕ) : Prop where
  range : ∀ x ∈ P, 4 * (I : ℤ) < mag x ∧ mag x ≤ ceiling n I
  forbidden : ∀ i ∈ F, 4 * i ∉ marks P
  separate : ∀ x ∈ P, ∀ y ∈ P, ∀ k ∈ factors, ∀ l ∈ factors,
    k * mag x = l * mag y → x = y ∧ k = l

theorem clean_empty (F : Finset ℤ) (n I : ℕ) : Clean ∅ F n I :=
  ⟨by simp, by simp [marks], by simp⟩

theorem Clean.subset {Q : Finset ℤ} (c : Clean P F n I) (sub : Q ⊆ P) : Clean Q F n I := by
  refine ⟨fun x hx => c.range x (sub hx), ?_, fun x hx y hy => c.separate x (sub hx) y (sub hy)⟩
  intro i hi h
  obtain ⟨⟨x, k⟩, ht, eq⟩ := mem_image.mp h
  obtain ⟨hx, hk⟩ := mem_product.mp ht
  exact c.forbidden i hi (eq ▸ member_mark (sub hx) hk)

def potential (P : Finset ℤ) (x : ℤ) := 4 * mag x ∈ marks P

theorem Clean.depth (c : Clean P F n I) {x : ℤ} (hx : potential P x) :
    (I : ℤ) < mag x ∧ mag x ≤ ceiling n I ∧ mag x ∉ F := by
  obtain ⟨⟨y, k⟩, ht, e⟩ := mem_image.mp hx
  obtain ⟨hy, hk⟩ := mem_product.mp ht
  have h := c.range y hy
  have free : mag x ∉ F := fun hf => c.forbidden _ hf hx
  change k * mag y = 4 * mag x at e
  change k ∈ factors at hk
  simp [factors] at hk
  refine ⟨?_, ?_, free⟩ <;> rcases hk with rfl | rfl | rfl <;> omega

/-- A legal pair of old ends or a translated pair preserving their old difference. -/
structure Ends (p q : ℤ) (n I : ℕ) : Prop where
  first : p ≠ 0
  second : q ≠ 0
  different : p ≠ q
  boundL : mag p ≤ ceiling n I
  boundR : mag q ≤ ceiling n I
  opposite : (0 < p ↔ 0 < q) ∨ mag q ≤ 2 * I

def batch (p q s : ℤ) := (family p q).image fun u => eval u s

private theorem top (H : Ends p q n I) (limit : 64 * mag s ≤ ceiling n I)
    (sign : 0 < p ↔ 0 < s) {u : Form} (hu : u ∈ family p q) :
    mag (eval u s) ≤ ceiling n I := by
  have h₁ := H.boundL
  have h₂ := H.boundR
  have h₃ := H.opposite
  have h₄ : 4 * (I : ℤ) ≤ ceiling n I := by unfold ceiling; omega
  unfold mag at *
  rw [mem_family] at hu
  unfold eval
  rcases hu with ⟨h, e | e | e | e⟩ | ⟨h, e | e | e | e⟩ | ⟨h, e | e | e | e⟩ <;>
    rw [h,e] <;> omega

private theorem all_free {B A : Finset ℤ}
    (free : ∀ x ∈ B, ∀ k ∈ factors, k * mag x ∉ A) : Disjoint A (marks B) := by
  apply disjoint_left.mpr
  intro w hw h
  obtain ⟨⟨x,k⟩, ht, rfl⟩ := mem_image.mp h
  obtain ⟨hx,hk⟩ := mem_product.mp ht
  exact free x hx k hk hw

private theorem fresh (H : Ends p q n I) (safe : Safe p q s (avoid P F I))
    (limit : 64 * mag s ≤ ceiling n I) (sign : 0 < p ↔ 0 < s) :
    Clean (batch p q s) F n I ∧ Disjoint (marks P) (marks (batch p q s)) ∧
      Set.InjOn (fun u => eval u s) ↑(family p q) := by
  have free (x : ℤ) (hx : x ∈ batch p q s) (k : ℤ) (hk : k ∈ factors) :
      k * mag x ∉ avoid P F I := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact safe.disjoint u hu k hk
  have hd := all_free free
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have low := free x hx 1 (by decide)
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    refine ⟨?_, top H limit sign hu⟩
    by_contra! h
    apply low
    apply mem_union_right
    rw [one_mul]
    exact mem_Icc.mpr ⟨Int.natCast_nonneg (eval u s).natAbs, h⟩
  · intro i hi
    exact disjoint_left.mp hd (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, hi, rfl⟩)))
  · intro x hx y hy k hk l hl eq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨rfl, e⟩ := safe.distinct u hu v hv k hk l hl eq
    exact ⟨rfl, e⟩
  · exact hd.mono_left fun _ hw => mem_union_left _ (mem_union_left _ hw)
  · intro u hu v hv eq
    change eval u s = eval v s at eq
    exact (safe.distinct _ hu _ hv 1 (by decide) 1 (by decide) (by rw [eq])).1

theorem Clean.union {Q : Finset ℤ} (a : Clean P F n I) (b : Clean Q F n I)
    (dis : Disjoint (marks P) (marks Q)) : Clean (P ∪ Q) F n I := by
  refine ⟨fun x hx => (mem_union.mp hx).elim (a.range x) (b.range x), ?_, ?_⟩
  · intro i hi h
    obtain ⟨⟨x,k⟩, ht, e⟩ := mem_image.mp h
    obtain ⟨hx,hk⟩ := mem_product.mp ht
    rcases mem_union.mp hx with hx | hx
    · exact a.forbidden _ hi (e ▸ member_mark hx hk)
    · exact b.forbidden _ hi (e ▸ member_mark hx hk)
  · intro x hx y hy k hk l hl e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact a.separate _ hx _ hy k hk l hl e
    · exact (disjoint_left.mp dis (e ▸ member_mark hx hk) (member_mark hy hl)).elim
    · exact (disjoint_left.mp dis (member_mark hy hl) (e ▸ member_mark hx hk)).elim
    · exact b.separate _ hx _ hy k hk l hl e

theorem add_batch (H : Ends p q n I) (free : Clean P F n I) (hp : P.card ≤ n) (hf : F.card ≤ I) :
    ∃ s, (4 : ℤ) ∣ s ∧ Clean (P ∪ batch p q s) F n I ∧
      Disjoint (marks P) (marks (batch p q s)) ∧ Set.InjOn (fun u => eval u s) ↑(family p q) := by
  obtain ⟨s, hs, _, limit, sign, safe⟩ := trial H.first H.second (avoid P F I) (avoid_size hp hf)
  obtain ⟨hc, dis, inj⟩ := fresh H safe limit sign
  exact ⟨s, hs, free.union hc dis, dis, inj⟩

#print axioms add_batch

end Cut.Restore.Signed
