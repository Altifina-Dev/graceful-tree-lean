import Cut.RestWindow

/-!
Postponing the choice of extensions. Up to the change of lists we
use the original goal. After the change we take out one X, one Y
and two payments per resting endpoint. Only the payments may be
below the next intermediate cutoff.
-/

namespace Cut.Opening.Prepare.Rest
open List Exchange Schedule

structure Remaining (G A : Goal) (t r : ℕ) : Prop where
  x : ∃ xs, (A.x ++ xs).Perm G.x ∧ xs.length ≤ r ∧ ∀ v ∈ xs, t ≤ v
  y : ∃ ys, (A.y ++ ys).Perm G.y ∧ ys.length ≤ r ∧ ∀ v ∈ ys, t ≤ v
  z : ∃ zs, (A.sums ++ zs).Perm G.sums ∧ zs.length ≤ 2*r

variable {U V p k w n t r : ℕ} {G A : Goal} {i : Cutoff} {px py pm : List ℕ}
    {es : List Edge}

theorem unchanged (G : Goal) (t r : ℕ) : Remaining G G t r := by
  constructor
  · exact ⟨[],by simp,by simp,by simp⟩
  · exact ⟨[],by simp,by simp,by simp⟩
  · exact ⟨[],by simp,by simp⟩

private theorem before_removed {xs ys zs : List ℕ} (h : (ys ++ zs).Perm xs) (t : ℕ) :
    before t ys ≤ before t xs ∧ before t xs ≤ before t ys + zs.length := by
  have he := (h.filter (· < t)).length_eq
  rw [filter_append,length_append] at he
  unfold before
  have len := length_filter_le (fun i => decide (i < t)) zs
  omega

private theorem before_same {xs ys zs : List ℕ} (h : (ys ++ zs).Perm xs)
    (low : ∀ v ∈ zs, t ≤ v) : before t ys = before t xs := by
  have he := (h.filter (· < t)).length_eq
  have clear : zs.filter (· < t) = [] :=
    filter_eq_nil_iff.mpr (fun x hx => by simp [Nat.not_lt.mpr (low x hx)])
  rw [filter_append,clear,append_nil] at he
  exact he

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

theorem Remaining.localTest (rem : Remaining G A i.t r)
    (part : Partition U V p k G.x G.y G.sums G.marks px py pm es)
    (simple : A.simple) (h : Balance px py es i.t w i.e)
    (hl : i.l ≤ w) (he : i.e ≤ w) (pos : 0 < w)
    (hx : i.t+i.l+i.e ≤ U) (hy : i.t+i.e ≤ V) (hz : 2*i.t+i.e ≤ U+V-k)
    (rank : freeAt U px i.t = i.b) (small : 8*r ≤ i.e) :
    i.Local A := by
  obtain ⟨xs,x,dx,xsLow⟩ := rem.x
  obtain ⟨ys,y,dy,_⟩ := rem.y
  obtain ⟨zs,z,dz⟩ := rem.z
  have room := h.deep
  have few := h.few
  have exactX : before i.t px + i.b = i.t := by unfold freeAt at rank; omega
  have skew := h.skew
  have paid := h.paid
  rw [abs_le] at skew paid
  have eq : before i.t A.x = i.b := (before_same x xsLow).trans
    ((count_free part.xRanks _).symm.trans rank)
  refine ⟨by omega,by omega,eq,?_,?_,?_,?_⟩
  · have near := h.x.delta (a := i.t-i.l-i.e) (b := i.t) (by omega) (by omega)
    have old := (before_removed x (i.t-i.l-i.e)).1
    rw [← count_free part.xRanks] at old
    have := holes_eq (a := i.t-i.l-i.e) (b := i.t) simple.1 (by omega) (by omega)
    unfold freeAt at old
    omega
  · have near := h.x.delta (a := i.t) (b := i.t+i.l+i.e) (by omega) (by omega)
    have old := (before_removed x (i.t+i.l+i.e)).2
    rw [← count_free part.xRanks] at old
    have := holes_eq (a := i.t) (b := i.t+i.l+i.e) simple.1 (by omega) (by omega)
    unfold freeAt at old
    omega
  · apply close_of_counts simple.2.1 (by omega) (by omega)
    · have near := h.y.delta (a := i.t-i.e) (b := i.t) (by omega) (by omega)
      have old := (before_removed y (i.t-i.e)).1
      rw [← count_free part.yRanks] at old
      unfold freeAt at old
      omega
    · have near := h.y.delta (a := i.t) (b := i.t+i.e) (by omega) (by omega)
      have old := (before_removed y (i.t+i.e)).2
      rw [← count_free part.yRanks] at old
      unfold freeAt at old
      omega
  · apply close_of_counts simple.2.2.1 (by omega) (by omega)
    · have near := h.z.delta (a := 2*i.t-i.e) (b := 2*i.t) (by omega) (by omega)
      have old := (before_removed z (2*i.t-i.e)).1
      rw [← count_free part.paid] at old
      unfold freeAt at old
      omega
    · have near := h.z.delta (a := 2*i.t) (b := 2*i.t+i.e) (by omega) (by omega)
      have old := (before_removed z (2*i.t+i.e)).2
      rw [← count_free part.paid] at old
      unfold freeAt at old
      omega

end Cut.Opening.Prepare.Rest
