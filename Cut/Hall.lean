import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
Hall insertion for the distant pairs in Section 12.
The labels of the arrows are arbitrary, so repeated offsets retain their multiplicities.
-/

namespace Cut.Hall
open Finset

variable {ι G : Type*} [AddCommGroup G]

/-- A partial assignment with permitted tails and heads given by `P` and `Q`. -/
private structure Fits (s : Finset ι) (x d : ι → G) (P Q : G → Prop) : Prop where
  tails : Set.InjOn x ↑s
  heads : Set.InjOn (fun i => x i + d i) ↑s
  allowed : ∀ i ∈ s, P (x i) ∧ Q (x i + d i)

omit [AddCommGroup G] in
private lemma extend_inj [DecidableEq ι] {s : Finset ι} {f g : ι → G} {t : ι}
    (hf : Set.InjOn f ↑s) (he : ∀ i ∈ s, g i = f i ∧ f i ≠ g t) :
    Set.InjOn g ↑(insert t s) := by
  intro i hi j hj h
  simp only [mem_coe, mem_insert] at hi hj
  rcases hi with rfl | hi <;> rcases hj with rfl | hj
  · rfl
  · exact ((he j hj).2 ((he j hj).1.symm.trans h.symm)).elim
  · exact ((he i hi).2 ((he i hi).1.symm.trans h)).elim
  · exact hf hi hj (((he i hi).1.symm.trans h).trans (he j hj).1)

/-- The invariant is `C = (u - d t) + v`. The tail tried at this step is `C - v`.
When it is occupied we set aside the arrow to `u` and reinsert the displaced
arrow in a smaller set. All later trials use the reflections of untouched heads. -/
private lemma reinsert [DecidableEq ι] (x d : ι → G) (C : G)
    (s : Finset ι) (t : ι) (u v : G) (P Q : G → Prop)
    (ht : t ∉ s) (h : Fits s x d P Q) (huv : u ≠ v)
    (free : ∀ i ∈ s, x i + d i ≠ u ∧ x i + d i ≠ v)
    (hu : Q u) (hv : Q v) (ha : P (C - v))
    (fresh : ∀ i ∈ s, P (C - (x i + d i))) (hc : C - v + d t = u) :
    ∃ y, Fits (insert t s) y d P Q := by
  induction s using Finset.strongInductionOn generalizing t u v P Q with
  | _ s ih =>
    have step : ∃ y, Fits s y d (fun a => P a ∧ a ≠ C - v) (fun b => Q b ∧ b ≠ u) := by
      by_cases occ : ∃ j ∈ s, x j = C - v
      · obtain ⟨j, hj, hjx⟩ := occ
        have avoid (i : ι) (hi : i ∈ s) : C - (x i + d i) ≠ C - v :=
          fun e => (free i hi).2 (sub_right_inj.mp e)
        rw [← insert_erase hj]
        refine ih (s.erase j) (erase_ssubset hj) j v (x j + d j)
          (fun a => P a ∧ a ≠ C - v) (fun b => Q b ∧ b ≠ u)
          (notMem_erase _ _) ?_ (free j hj).2.symm ?_ ⟨hv, huv.symm⟩
          ⟨(h.allowed j hj).2, (free j hj).1⟩ ⟨fresh j hj, avoid j hj⟩ ?_ ?_
        · refine ⟨h.tails.mono (erase_subset _ _), h.heads.mono (erase_subset _ _), ?_⟩
          intro i hi
          obtain ⟨hne, his⟩ := mem_erase.mp hi
          exact ⟨⟨(h.allowed i his).1, fun e => hne (h.tails his hj (e.trans hjx.symm))⟩,
            (h.allowed i his).2, (free i his).1⟩
        · intro i hi
          obtain ⟨hne, his⟩ := mem_erase.mp hi
          exact ⟨(free i his).2, fun e => hne (h.heads his hj e)⟩
        · intro i hi
          exact ⟨fresh i (mem_of_mem_erase hi), avoid i (mem_of_mem_erase hi)⟩
        · rw [hjx]
          abel
      · exact ⟨x, h.tails, h.heads, fun i hi =>
          ⟨⟨(h.allowed i hi).1, fun e => occ ⟨i, hi, e⟩⟩,
            (h.allowed i hi).2, (free i hi).1⟩⟩
    obtain ⟨y, hy⟩ := step
    let z := Function.update y t (C - v)
    have zt : z t = C - v := Function.update_self ..
    have zs (i : ι) (hi : i ∈ s) : z i = y i :=
      Function.update_of_ne (show i ≠ t from fun e => ht (e ▸ hi)) ..
    refine ⟨z, extend_inj hy.tails ?_, extend_inj hy.heads ?_, ?_⟩
    · intro i hi
      exact ⟨zs i hi, zt.symm ▸ (hy.allowed i hi).1.2⟩
    · intro i hi
      simp only [zs i hi, zt, hc, true_and]
      exact (hy.allowed i hi).2.2
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [zt, hc]
        exact ⟨ha, hu⟩
      · rw [zs i hi]
        exact ⟨(hy.allowed i hi).1.1, (hy.allowed i hi).2.1⟩

/-- Two spare heads permit insertion with all earlier displacements preserved. -/
theorem insert_arrow [DecidableEq ι] (s : Finset ι) (t : ι) (ht : t ∉ s) (x d : ι → G)
    (hx : Set.InjOn x ↑s) (hd : Set.InjOn (fun i => x i + d i) ↑s)
    (u v : G) (huv : u ≠ v) (free : ∀ i ∈ s, x i + d i ≠ u ∧ x i + d i ≠ v) :
    ∃ y : ι → G, Set.InjOn y ↑(insert t s) ∧
      Set.InjOn (fun i => y i + d i) ↑(insert t s) := by
  obtain ⟨y, hy⟩ := reinsert x d (u - d t + v) s t u v (fun _ => True) (fun _ => True)
    ht ⟨hx, hd, fun _ _ => ⟨trivial, trivial⟩⟩ huv free trivial trivial trivial
    (fun _ _ => trivial) (by abel)
  exact ⟨y, hy.tails, hy.heads⟩

/-- Prescribe strictly fewer displacements than the order of a finite abelian group. -/
theorem arrows_on [Fintype G] (d : ι → G) (s : Finset ι)
    (h : s.card < Fintype.card G) :
    ∃ x : ι → G, Set.InjOn x ↑s ∧ Set.InjOn (fun i => x i + d i) ↑s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨d, by simp, by simp⟩
  | @insert t s ht ih =>
    rw [card_insert_of_notMem ht] at h
    obtain ⟨x, hx, hd⟩ := ih (by omega)
    let heads := s.image fun i => x i + d i
    have size : heads.card = s.card := card_image_of_injOn hd
    obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card
      (show heads.card < (univ : Finset G).card by rw [size, card_univ]; omega)
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert u heads).card < (univ : Finset G).card by
        rw [card_insert_of_notMem hu, size, card_univ]
        exact h)
    rw [mem_insert, not_or] at hv
    obtain ⟨hvu, hv⟩ := hv
    refine insert_arrow s t ht x d hx hd u v (Ne.symm hvu) ?_
    intro i hi
    exact ⟨fun e => hu (mem_image.mpr ⟨i, hi, e⟩), fun e => hv (mem_image.mpr ⟨i, hi, e⟩)⟩

/-- Cyclic form, with one label for each pair of leaves. -/
theorem cyclic [Fintype ι] {p : ℕ} (size : Fintype.card ι = p) (e : ι → ZMod (p + 1)) :
    ∃ x : ι → ZMod (p + 1), Function.Injective x ∧ Function.Injective (fun i => x i + e i) := by
  obtain ⟨x, hx, he⟩ := arrows_on e univ (by rw [card_univ, size, ZMod.card]; omega)
  exact ⟨x, fun _ _ h => hx (mem_univ _) (mem_univ _) h,
    fun _ _ h => he (mem_univ _) (mem_univ _) h⟩

#print axioms cyclic

end Cut.Hall
