import Cut.JoinLayout

/-!
Scalar choices for the inner opening. The integer d is the number of
exceptions and 2d+1 is the number of interlaced squares. The cost at
width l includes a provisional allowance of 2k for each exception.
-/

namespace Cut.Join.Grid

variable {m h k B J d l M a Q S D : ℕ}

structure Copies (k h m d : ℕ) : Prop where
  even : d % 2 = 0
  few : d*h ≤ k
  small : d ≤ m
  none : k ≤ 128*h ↔ d = 0
  many : d ≠ 0 → 32 ≤ d ∧ k ≤ 2*h*(2*d+1) ∧ (2*d+1)*h ≤ k

theorem copies (hh : 0 < h) (hb : 40*B ≤ h) (large : k ≤ 20*(h+B*m)) :
    ∃ d, Copies k h m d := by
  by_cases hn : k ≤ 128*h
  · exact ⟨0,rfl,by simp,Nat.zero_le _,by simp [hn],fun e => (e rfl).elim⟩
  have he : ∃ t, k ≤ 2*h*(4*t+1) := by
    exact ⟨k,by nlinarith⟩
  let t := Nat.find he
  have ht : k ≤ 2*h*(4*t+1) := Nat.find_spec he
  have ht' : 16 ≤ t := by
    by_contra e
    have := Nat.mul_le_mul_left (2*h) (show 4*t+1 ≤ 64 by omega)
    rw [Nat.mul_comm (2*h) 64] at this
    omega
  have hu : (4*t+1)*h ≤ k := by
    have hl : ¬k ≤ 2*h*(4*(t-1)+1) := Nat.find_min he (m := t-1) (show t-1 < t by omega)
    have ha := Nat.mul_le_mul_left h (show 4*t+1 ≤ 2*(4*(t-1)+1) by omega)
    rw [Nat.mul_comm (4*t+1),Nat.mul_comm 2 h] at *
    rw [Nat.mul_assoc h 2] at hl
    omega
  have hf : 2*t*h ≤ k := (Nat.mul_le_mul_right h (show 2*t ≤ 4*t+1 by omega)).trans hu
  have hs : 2*t ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hh
    have hb' := Nat.mul_le_mul_right m hb
    rw [Nat.mul_assoc 40 B m,Nat.mul_comm h m] at hb'
    rw [Nat.mul_add] at large
    omega
  refine ⟨2*t,by omega,hf,hs,by omega,fun _ => ⟨by omega,?_,?_⟩⟩
  · rw [show 2*(2*t)+1 = 4*t+1 by omega]
    exact ht
  · rw [show 2*(2*t)+1 = 4*t+1 by omega]
    exact hu

def allowance (k d l : ℕ) :=
  let q := (2*d+1)*l
  q*q+q+d*(4*k+1)

theorem largest_square (lo : allowance k d 0 + S < k*(k-1)+D) :
    ∃ l M, 0 < M ∧ M ≤ (2*d+1)*(2*((2*d+1)*l)+(2*d+1)+1) ∧
      allowance k d l + S + M = k*(k-1)+D := by
  let T := k*(k-1)+D
  have he : ∃ r, T ≤ allowance k d r + S := by
    have hq : T ≤ (2*d+1)*T := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨T,?_⟩
    simp only [allowance]
    omega
  let r := Nat.find he
  have ht : T ≤ allowance k d r + S := Nat.find_spec he
  have hp : 0 < r := by
    by_contra e
    rw [show r = 0 by omega] at ht
    exact lo.not_ge ht
  let l := r-1
  have hn : allowance k d l + S < T := lt_of_not_ge
    (Nat.find_min he (m := l) (show l < r by unfold l; omega))
  have step : allowance k d r = allowance k d l + (2*d+1)*(2*((2*d+1)*l)+(2*d+1)+1) := by
    rw [show r = l+1 by unfold l; omega]
    unfold allowance
    ring
  rw [step] at ht
  refine ⟨l,T-(allowance k d l+S),by omega,by omega,?_⟩
  exact Nat.add_sub_of_le hn.le

#print axioms copies
#print axioms largest_square

/-- Accuracy can be prescribed by increasing the initial scales. -/
theorem square_accuracy (hk : 0 < k) (hj : 0 < J) (ha : 100*J*(2*d+1) ≤ k)
    (hs : 100*J*S ≤ k*k) (hd : 100*J*D ≤ k*k) :
    ∃ l M, 0 < M ∧ M ≤ (2*d+1)*(2*((2*d+1)*l)+(2*d+1)+1) ∧
      allowance k d l + S + M = k*(k-1)+D ∧
      J*((2*d+1)*l) ≤ J*k+k ∧ J*k ≤ J*((2*d+1)*l)+k := by
  let a := 2*d+1
  have ha' : 100*J*a ≤ k := ha
  have aok : a ≤ k := (Nat.le_mul_of_pos_left a (by omega : 0 < 100*J)).trans ha'
  have ae : 1 ≤ a := by unfold a; omega
  have ak : k ≤ a*k := Nat.le_mul_of_pos_left _ ae
  have paid : d*(4*k+1) ≤ 5*(a*k) := by
    calc
      _ ≤ a*(5*k) := Nat.mul_le_mul (by unfold a; omega) (by omega)
      _ = _ := by ring
  have cost : 100*J*(a*k) ≤ k*k := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ha'
  have small : 100*(a*k) ≤ k*k := by
    exact (Nat.mul_le_mul_right _ (show 100 ≤ 100*J by omega)).trans cost
  have smallS : 100*S ≤ k*k :=
    (Nat.mul_le_mul_right _ (show 100 ≤ 100*J by omega)).trans hs
  have he : k*(k-1)+k = k*k := by
    rw [← Nat.mul_succ,show (k-1).succ = k by omega]
  have low : allowance k d 0 + S < k*(k-1)+D := by
    simp only [allowance,Nat.mul_zero,Nat.zero_add]
    omega
  obtain ⟨l,M,hM,limit,eq⟩ := largest_square low
  let Q := a*l
  change M ≤ a*(2*Q+a+1) at limit
  have balance : Q*Q+Q+d*(4*k+1)+S+M = k*(k-1)+D := eq
  refine ⟨l,M,hM,limit,eq,?_,?_⟩
  · change J*Q ≤ J*k+k
    by_cases h : Q ≤ k
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    have h₁ : k*Q ≤ k*k+D := (Nat.mul_le_mul_right Q (by omega : k ≤ Q)).trans (by omega)
    have h₂ : J*D ≤ k*k :=
      (Nat.mul_le_mul_right _ (show J ≤ 100*J by omega)).trans hd
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = J*(k*Q) := by ring
      _ ≤ J*(k*k+D) := Nat.mul_le_mul_left _ h₁
      _ = k*(J*k)+J*D := by ring
      _ ≤ k*(J*k)+k*k := Nat.add_le_add_left h₂ _
      _ = _ := by ring
  · change J*k ≤ J*Q+k
    by_cases h : k ≤ Q
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    have lim : M ≤ 4*(a*k) :=
      limit.trans ((Nat.mul_le_mul_left a (show 2*Q+a+1 ≤ 4*k by omega)).trans_eq (by ring))
    have less : k*k ≤ k*Q + 11*(a*k) + S := by
      have := Nat.mul_le_mul_right Q (show Q ≤ k by omega)
      omega
    rw [Nat.mul_assoc 100 J] at cost hs
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = J*(k*k) := by ring
      _ ≤ J*(k*Q + 11*(a*k) + S) := Nat.mul_le_mul_left _ less
      _ = k*(J*Q)+11*(J*(a*k))+J*S := by ring
      _ ≤ k*(J*Q)+k*k := by omega
      _ = _ := by ring

#print axioms square_accuracy

theorem Copies.sizes (c : Copies k h m d) (lower : h ≤ 64*k)
    (q₁ : 200*((2*d+1)*l) ≤ 201*k) (q₂ : 199*k ≤ 200*((2*d+1)*l)) :
    h ≤ 128*l ∧ l ≤ 129*h := by
  by_cases he : d = 0
  · have hk : k ≤ 128*h := by
      exact c.none.mpr he
    rw [he] at q₁ q₂
    omega
  · obtain ⟨_,hk,hk'⟩ := c.many he
    have apos : 0 < 2*d+1 := by omega
    constructor
    · apply Nat.le_of_mul_le_mul_left _ apos
      rw [show (2*d+1)*(128*l) = 128*((2*d+1)*l) by ring]
      omega
    · apply Nat.le_of_mul_le_mul_left _ apos
      rw [show (2*d+1)*(129*h) = 129*(h*(2*d+1)) by ring]
      rw [Nat.mul_assoc 2] at hk
      omega

theorem extreme {E : ℕ} (hj : 200 ≤ J) (he : 1 ≤ E)
    (hb : 2000000*J*E ≤ B) (lower : h+B*m ≤ 64*k)
    (small : S ≤ 4*E*m*m) : 100*J*S ≤ k*k := by
  have pos : 0 < B := lt_of_lt_of_le (Nat.mul_pos (by omega) he) hb
  have size : 4096*(100*J*(4*E*m*m)) ≤ (B*m)*(B*m) := by
    calc
      _ = 1638400*J*E*m*m := by ring
      _ ≤ 2000000*J*E*m*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
      _ ≤ B*m*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
      _ ≤ B*(B*m*m) := Nat.le_mul_of_pos_left _ pos
      _ = _ := by ring
  have upper : (B*m)*(B*m) ≤ 4096*(k*k) := by
    rw [show 4096*(k*k) = (64*k)*(64*k) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (Nat.mul_le_mul_left (100*J) small).trans
    (Nat.le_of_mul_le_mul_left (size.trans upper) (by decide))

#print axioms Copies.sizes

theorem inner_squares {E : ℕ} (hj : 200 ≤ J) (he : 1 ≤ E)
    (hb : 2000000*J*E ≤ B) (hh : 40*B ≤ h)
    (lower : h+B*m ≤ 64*k) (upper : k ≤ 20*(h+B*m))
    (small : S ≤ 4*E*m*m) (delta : D ≤ 4*m*m) :
    ∃ d l M, Copies k h m d ∧ h ≤ 128*l ∧ l ≤ 129*h ∧
      0 < M ∧ M ≤ (2*d+1)*(2*((2*d+1)*l)+(2*d+1)+1) ∧
      allowance k d l + S + M = k*(k-1)+D ∧
      J*((2*d+1)*l) ≤ J*k+k ∧ J*k ≤ J*((2*d+1)*l)+k := by
  have large := (Nat.le_mul_of_pos_right (2000000*J) he).trans hb
  obtain ⟨d,c⟩ := copies (by omega) hh upper
  have ha : 100*J*(2*d+1) ≤ k := by
    by_cases hz : d = 0
    · rw [hz]; omega
    · have h' := (c.many hz).2.2
      rw [Nat.mul_comm (2*d+1)] at h'
      exact (Nat.mul_le_mul_right _ (show 100*J ≤ h by omega)).trans h'
  have smallD : D ≤ 4*E*m*m :=
    delta.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨l,M,hm,bound,eq,hi,lo⟩ := square_accuracy (by omega) (by omega) ha
    (extreme hj he hb lower small) (extreme hj he hb lower smallD)
  let Q := (2*d+1)*l
  have q₁ : 200*Q ≤ 201*k := by
    by_cases e : Q ≤ k
    · omega
    have := Nat.mul_le_mul_right (Q-k) hj
    rw [Nat.mul_sub,Nat.mul_sub] at this
    change J*Q ≤ J*k+k at hi
    omega
  have q₂ : 199*k ≤ 200*Q := by
    have := Nat.mul_le_mul_right (k-Q) hj
    rw [Nat.mul_sub,Nat.mul_sub] at this
    change J*k ≤ J*Q+k at lo
    omega
  obtain ⟨hl,hu⟩ := c.sizes (by omega) q₁ q₂
  exact ⟨d,l,M,c,hl,hu,hm,bound,eq,hi,lo⟩

theorem residual {Q : ℕ} (hd : 32 ≤ d) (ha : 100*(2*d+1) ≤ k)
    (hi : 200*Q ≤ 201*k) (hm : 0 < M) (bound : M ≤ (2*d+1)*(2*Q+(2*d+1)+1)) :
    ∃ r Z : ℕ, 1 ≤ r ∧ r ≤ 2 ∧ r+2*Z = 4*d*k+M ∧ 2*d*k ≤ Z ∧ 10*Z ≤ 41*d*k := by
  have a : 100*(2*Q+(2*d+1)+1) ≤ 203*k := by omega
  have b : 100*M ≤ 203*(2*d+1)*k := by
    calc
      _ ≤ 100*((2*d+1)*(2*Q+(2*d+1)+1)) := Nat.mul_le_mul_left _ bound
      _ = (2*d+1)*(100*(2*Q+(2*d+1)+1)) := by ring
      _ ≤ (2*d+1)*(203*k) := Nat.mul_le_mul_left _ a
      _ = _ := by ring
  have e : 100*M ≤ 420*(d*k) := by
    apply b.trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc 4,Nat.mul_assoc 2,Nat.mul_assoc 41]
  exact ⟨1+(M-1)%2,2*(d*k)+(M-1)/2,by omega,by omega,by omega,by omega,by omega⟩

#print axioms inner_squares
#print axioms residual

end Cut.Join.Grid
