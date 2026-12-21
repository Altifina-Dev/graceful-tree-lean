import Cut.PrepareEnd

/-!
Test local positions using only the prescribed part. The free list
has exactly min(t,U) minus the number of prescribed positions below t
in a universe of size U. This also handles tests beyond the endpoint.
-/

namespace Cut.Opening.Prepare
open List Exchange

private theorem holes_eq {xs : List ℕ} (hd : xs.Nodup) {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    before b xs + holes xs a (b-1) = before a xs+(b-a) := by
  let A := (xs.filter (· < a)).toFinset
  let B := (xs.filter (· < b)).toFinset
  have lenA : A.card = before a xs := toFinset_card_of_nodup (hd.filter _)
  have lenB : B.card = before b xs := toFinset_card_of_nodup (hd.filter _)
  have sub : A ⊆ B := by
    intro i hi
    simp only [A,B,mem_toFinset,mem_filter,decide_eq_true_eq] at hi ⊢
    exact ⟨hi.1,lt_of_lt_of_le hi.2 hab⟩
  have eq : B \ A = Finset.Icc a (b-1) ∩ xs.toFinset := by
    ext i
    simp only [A,B,Finset.mem_sdiff,mem_toFinset,mem_filter,decide_eq_true_eq,Finset.mem_Icc,
      Finset.mem_inter]
    by_cases h : i ∈ xs <;> simp only [h,true_and,and_true,false_and,and_false]
    omega
  have k := Finset.card_sdiff_add_card_inter (Finset.Icc a (b-1)) xs.toFinset
  rw [← eq,Finset.card_sdiff_of_subset sub,Nat.card_Icc] at k
  have he := Finset.card_le_card sub
  unfold holes
  omega

private theorem close_of_counts {xs : List ℕ} (hd : xs.Nodup) {e n t : ℕ}
    (ht : 0 < t) (he : e ≤ t)
    (lo : before (t-e) xs ≤ n) (hi : n ≤ before (t+e) xs) : Close xs t n e := by
  have a := holes_eq (a := t-e) (b := t) hd (by omega) ht
  have b := holes_eq (a := t) (b := t+e) hd (by omega) (by omega)
  constructor <;> omega

def freeAt (U : ℕ) (prescribed : List ℕ) (t : ℕ) := min U t - before t prescribed

theorem count_free {xs ps : List ℕ} {U : ℕ} (h : (xs ++ ps).Perm (range U)) (t : ℕ) :
    freeAt U ps t = before t xs := by
  have hr : before t (range U) = min U t := by
    by_cases hp : U ≤ t
    · have eq : (range U).filter (· < t) = range U := filter_eq_self.mpr (by
        intro i hi
        exact decide_eq_true (lt_of_lt_of_le (mem_range.mp hi) hp))
      rw [before,eq,length_range,Nat.min_eq_left hp]
    · have ht := (initial_interval (xs := range U) (u := 0) (n := t) pairwise_lt_range
        (fun _ _ => Nat.zero_le _) (fun _ hi => mem_range.mpr (by
          have := mem_interval_iff.mp hi; omega))).1
      rw [zero_add] at ht
      rw [Nat.min_eq_right (by omega : t ≤ U),ht]
  have he := (h.filter (· < t)).length_eq
  rw [filter_append,length_append] at he
  change before t xs + before t ps = before t (range U) at he
  unfold freeAt
  omega

/-- Scalar inequalities on the three omitted lists. A prescribed
exception is counted at its payment, just as in the actual lists. -/
structure Counts (U V k : ℕ) (px py : List ℕ) (es : List Edge) (j : Cutoff) : Prop where
  pos : 0 < j.t
  room : j.l+j.e ≤ j.t
  below : j.l ≤ j.b
  rank : freeAt U px j.t = j.b
  xLow : freeAt U px (j.t-j.l-j.e) ≤ j.b-j.l
  xHigh : j.b+j.l ≤ freeAt U px (j.t+j.l+j.e)
  yLow : freeAt V py (j.t-j.e) ≤ j.b
  yHigh : j.b ≤ freeAt V py (j.t+j.e)
  zLow : freeAt (U+V-k) (es.map Edge.payment) (2*j.t-j.e) ≤ 2*j.b
  zHigh : 2*j.b ≤ freeAt (U+V-k) (es.map Edge.payment) (2*j.t+j.e)

theorem Counts.localBounds {U V p k : ℕ} {px py pm : List ℕ} {es : List Edge}
    {G : Goal} {j : Cutoff} (h : Counts U V k px py es j)
    (part : Partition U V p k G.x G.y G.sums G.marks px py pm es) : j.Local G := by
  have hg := simple part
  obtain ⟨ht,hr,hb,rank,xl,xh,yl,yh,zl,zh⟩ := h
  rw [count_free part.xRanks] at rank xl xh
  rw [count_free part.yRanks] at yl yh
  rw [count_free part.paid] at zl zh
  have lo := holes_eq (a := j.t-j.l-j.e) (b := j.t) hg.1 (by omega) ht
  have hi := holes_eq (a := j.t) (b := j.t+j.l+j.e) hg.1 (by omega) (by omega)
  exact ⟨hr,hb,rank,by omega,by omega,close_of_counts hg.2.1 ht (by omega) yl yh,
    close_of_counts hg.2.2.1 (by omega) (by omega) zl zh⟩

#print axioms Counts.localBounds

end Cut.Opening.Prepare
