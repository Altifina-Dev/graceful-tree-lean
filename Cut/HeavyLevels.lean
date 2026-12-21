import Cut.SiteInterface
import Cut.ScaleHighSelect

/-!
Count heavy sites level by level. At group j any set of at
most 6 + 16j vertices may already be occupied. A level with
at least 14 + 16j sites supplies the entire group at that level.
-/

namespace Cut.Heavy

open Finset

variable {V : Type*}

def available (A : Finset V) (w : V → ℕ) (d : ℕ) :=
  A.filter (fun v => 12*d ≤ w v)

def hits (G q : ℕ) :=
  ((range G).filter (fun j => 14 + 16*j ≤ q)).card

def quota (A : Finset V) (w : V → ℕ) (B j : ℕ) :=
  ((range B).filter (fun d => 14 + 16*j ≤ (available A w (d+1)).card)).card

variable {A : Finset V} {w : V → ℕ} {B G q L j : ℕ}

theorem hits_bound (lo : 16 ≤ L) (hi : q ≤ L*G) : q ≤ 14 + L * hits G q := by
  by_cases e : G ≤ hits G q
  · exact hi.trans ((Nat.mul_le_mul_left _ e).trans (Nat.le_add_left _ _))
  have small : q < 14 + 16*hits G q := by
    by_contra! h
    have incl : range (hits G q + 1) ⊆
        (range G).filter (fun i => 14 + 16*i ≤ q) := by
      intro i hi
      rw [mem_range] at hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    have bad : hits G q + 1 ≤ hits G q := by simpa [hits] using card_le_card incl
    omega
  exact small.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ lo) _)

theorem enough (many : 14 + 16*j ≤ A.card) :
    14 + 16*j ≤ (available A w (quota A w B j)).card := by
  let D := (range B).filter (fun d => 14 + 16*j ≤ (available A w (d+1)).card)
  change 14 + 16*j ≤ (available A w D.card).card
  by_cases zero : D.card = 0
  · simpa [available,zero] using many
  obtain ⟨d,hd,top⟩ := exists_max_image D id (card_pos.mp (Nat.pos_of_ne_zero zero))
  have sub : D ⊆ range (d+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (top i hi))
  have size := card_le_card sub
  rw [card_range] at size
  apply (mem_filter.mp hd).2.trans
  apply card_le_card
  intro v hv
  obtain ⟨h,m⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h,(Nat.mul_le_mul_left 12 size).trans m⟩

theorem quota_sum (A : Finset V) (w : V → ℕ) (B G : ℕ) :
    ∑ j ∈ range G, quota A w B j =
      ∑ d ∈ range B, hits G (available A w (d+1)).card := by
  simp only [quota,hits,card_filter]
  exact sum_comm

theorem levels (limit : A.card ≤ L*G) (lo : 16 ≤ L) :
    ∑ d ∈ range B, (available A w (d+1)).card ≤
      B * 14 + L * ∑ j ∈ range G, quota A w B j := by
  have cmp (d : ℕ) (_hd : d ∈ range B) :=
    hits_bound lo (show (available A w (d+1)).card ≤ L*G from
      (card_filter_le _ _).trans limit)
  simpa only [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum,quota_sum] using
    sum_le_sum cmp

theorem weight_bound (cap : ∀ v ∈ A, w v ≤ B) :
    ∑ v ∈ A, w v ≤ 11 * A.card + 12 * ∑ d ∈ range B, (available A w (d+1)).card := by
  have cmp (v : V) (hv : v ∈ A) :
      w v ≤ 11 + 12 * (((range B).filter (fun d => 12*(d+1) ≤ w v)).card) := by
    have := cap v hv
    have eq : (range B).filter (fun d => 12*(d+1) ≤ w v) = range (w v / 12) := by
      ext d
      simp only [mem_filter,mem_range]
      omega
    rw [eq,card_range]
    omega
  have h := sum_le_sum cmp
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm A.card,← mul_sum] at h
  simp only [available,card_filter] at h ⊢
  rw [sum_comm (s := range B)]
  exact h

#print axioms weight_bound
#print axioms levels

end Cut.Heavy
