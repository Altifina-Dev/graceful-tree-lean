import Cut.PrepareTrack

/-!
Quantitative counts for the sorted free lists. Rank bounds follow
from the number below a cutoff and the holes in a neighborhood of it.
-/

namespace Cut.Opening.Prepare
open List Exchange

def before (t : ℕ) (xs : List ℕ) := (xs.filter (· < t)).length

theorem before_head {xs : List ℕ} (h : xs.Pairwise (· < ·)) (t : ℕ) :
    xs.take (before t xs) = xs.filter (· < t) ∧
    ∀ a ∈ xs.drop (before t xs), t ≤ a := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hl,ht⟩ := pairwise_cons.mp h
    obtain ⟨p,q⟩ := ih ht
    by_cases hi : i < t
    · have eq : before t (i :: xs) = before t xs + 1 := by simp [before,hi]
      rw [eq,take_succ_cons,drop_succ_cons,p]
      exact ⟨by simp [hi],q⟩
    · have empty : xs.filter (· < t) = [] := filter_eq_nil_iff.mpr (by
        intro a ha
        have := hl a ha
        intro h'
        have := of_decide_eq_true h'
        omega)
      have eq : before t (i :: xs) = 0 := by simp [before,hi,empty]
      rw [eq,take_zero,drop_zero]
      refine ⟨by simp [hi,empty],?_⟩
      intro a ha
      rcases mem_cons.mp ha with rfl | ha
      · omega
      · have := hl a ha
        omega

theorem before_take {xs : List ℕ} (h : xs.Pairwise (· < ·)) {t n : ℕ}
    (hn : n ≤ before t xs) : ∀ a ∈ xs.take n, a < t := by
  intro i hi
  have he := take_subset_take_left xs hn hi
  rw [(before_head h t).1] at he
  exact of_decide_eq_true (mem_filter.mp he).2

theorem before_drop {xs : List ℕ} (h : xs.Pairwise (· < ·)) {t n : ℕ}
    (hn : before t xs ≤ n) : ∀ a ∈ xs.drop n, t ≤ a :=
  fun i hi => (before_head h t).2 i (drop_subset_drop_left xs hn hi)

theorem before_prefix {xs : List ℕ} (h : xs.Pairwise (· < ·)) {t n : ℕ}
    (hn : before t xs ≤ n) : before t (xs.take n) = before t xs := by
  have hz : (xs.drop n).filter (· < t) = [] := filter_eq_nil_iff.mpr (by
    intro i hi
    exact fun hit => (not_lt.mpr (before_drop h hn i hi)) (of_decide_eq_true hit))
  unfold before
  conv => rhs; rw [← take_append_drop n xs,filter_append,hz,append_nil]

theorem before_range {xs : List ℕ} (hd : xs.Nodup) {a b : ℕ} (hab : a ≤ b) :
    before b xs ≤ before a xs+(b-a) ∧
    before a xs+(b-a) ≤ before b xs+holes xs a (b-1) := by
  let A := (xs.filter (· < a)).toFinset
  let B := (xs.filter (· < b)).toFinset
  have lenA : A.card = before a xs := toFinset_card_of_nodup (hd.filter _)
  have lenB : B.card = before b xs := toFinset_card_of_nodup (hd.filter _)
  have sub : A ⊆ B := by
    intro i hi
    simp only [A,B,mem_toFinset,mem_filter,decide_eq_true_eq] at hi ⊢
    exact ⟨hi.1,lt_of_lt_of_le hi.2 hab⟩
  have left : B \ A ⊆ Finset.Ico a b := by
    intro i hi
    simp only [A,B,Finset.mem_sdiff,mem_toFinset,mem_filter,decide_eq_true_eq,Finset.mem_Ico] at hi ⊢
    exact ⟨le_of_not_gt (fun hl => hi.2 ⟨hi.1.1,hl⟩),hi.1.2⟩
  have right : Finset.Ico a b ⊆ (B \ A) ∪ (Finset.Icc a (b-1) \ xs.toFinset) := by
    intro i hi
    simp only [A,B,Finset.mem_union,Finset.mem_sdiff,mem_toFinset,mem_filter,
      decide_eq_true_eq,Finset.mem_Ico,Finset.mem_Icc] at hi ⊢
    by_cases hit : i ∈ xs
    · exact .inl ⟨⟨hit,hi.2⟩,fun h => (Nat.not_lt.mpr hi.1) h.2⟩
    · exact .inr ⟨by omega,hit⟩
  have h₁ := Finset.card_le_card left
  have h₂ := (Finset.card_le_card right).trans (Finset.card_union_le _ _)
  have h₃ := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset sub,Nat.card_Ico] at h₁ h₂
  unfold holes
  omega

/-- Count error plus local holes, on either side of t, is at most e. -/
structure Close (xs : List ℕ) (t n e : ℕ) : Prop where
  low : before t xs + holes xs (t-e) (t-1) ≤ n+e
  high : n + holes xs t (t+e-1) ≤ before t xs+e

theorem Close.rank {xs : List ℕ} {t n e : ℕ} (h : Close xs t n e)
    (hd : xs.Nodup) (he : e ≤ t) :
    before (t-e) xs ≤ n ∧ n ≤ before (t+e) xs := by
  have lo := (before_range (a := t-e) (b := t) hd (by omega)).2
  have hi := (before_range (a := t) (b := t+e) hd (by omega)).2
  have := h.low
  have := h.high
  omega

#print axioms before_head
#print axioms before_range
#print axioms Close.rank

end Cut.Opening.Prepare
