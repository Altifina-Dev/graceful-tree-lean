import Cut.JoinSquares

/-!
The initial inner grid and the exact sum of the exception offsets.
Each offset t contributes the correction 2(b₀+t)+1.
-/

namespace Cut.Join.Grid

open Finset G57

variable {m q N : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height z : Principal m → ℕ}
    {E B J k h d l r Z M : ℕ}

theorem scaled (grid : Coordinates side parent z) (E : ℕ) :
    Spaced side parent E (fun x => E*z x) := by
  constructor
  · intro x hx
    simp [grid.zero x hx]
  · intro x hx
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (grid.order x hx)
  · intro x y hs hn
    exact multiples (fun h => hn (grid.distinct x y hs h))
  · intro x y hs hn hx hy
    rw [← Nat.mul_add,← Nat.mul_add]
    exact multiples (fun h => hn (grid.edges x y hs hx hy h))

def innerSpan (side : Principal m → Bool) (parent : Principal m → Principal m)
    (z : Principal m → ℕ) (E : ℕ) :=
  ∑ x ∈ half side true, span parent (fun y => E*z y) x

theorem inner_bound (side : Principal m → Bool) (grid : Coordinates side parent z)
    (hm : 3 ≤ m) (E : ℕ) : innerSpan side parent z E ≤ 4*E*m*m := by
  have hc := card_le_univ (half side true)
  rw [Fintype.card_option,Fintype.card_fin] at hc
  calc
    _ ≤ ∑ _ ∈ half side true, 3*E*m := Finset.sum_le_sum
      (fun x _ => (Nat.sub_le _ _).trans (small_coordinate grid hm E x))
    _ = (half side true).card * (3*E*m) := by rw [sum_const,smul_eq_mul]
    _ ≤ (m+1)*(3*E*m) := Nat.mul_le_mul_right _ hc
    _ = (3*m+3)*(E*m) := by ring
    _ ≤ (4*m)*(E*m) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

def q₀ (d l : ℕ) := (2*d+1)*l
def b₀ (d l : ℕ) := q₀ d l * l

theorem exact_base (d l : ℕ) : (2*d+1)*b₀ d l = q₀ d l * q₀ d l := by
  unfold b₀ q₀
  ring

def innerRanks (z : Principal m → ℕ) (E d l r : ℕ) (x : Principal m) :=
  (b₀ d l + q₀ d l + r) + E*z x

def corrections (d l : ℕ) (ts : List ℕ) :=
  (ts.map (fun t => 2*(b₀ d l+t)+1)).sum

theorem corrections_sum (d l : ℕ) (ts : List ℕ) :
    corrections d l ts = ts.length * (2*b₀ d l+1) + 2*ts.sum := by
  induction ts with
  | nil => simp [corrections]
  | cons t ts ih =>
    unfold corrections at ih
    rw [corrections,List.map_cons,List.sum_cons,ih,
      List.length_cons,List.sum_cons,Nat.succ_mul ts.length]
    omega

structure Offset (k d l M r Z : ℕ) : Prop where
  positive : 0 < r
  root : r ≤ 2*l+2
  exactSum : r+2*Z = 4*d*k+M
  low : 2*d*k ≤ Z
  high : 10*Z ≤ 41*d*k

theorem choose_offset (cp : Copies k h m d) (ha : 100*(2*d+1) ≤ k)
    (hi : 200*q₀ d l ≤ 201*k) (hm : 0 < M) (bound : M ≤ (2*d+1)*(2*q₀ d l+(2*d+1)+1)) :
    ∃ r Z, Offset k d l M r Z := by
  by_cases hd : d = 0
  · subst d
    simp [q₀] at bound
    exact ⟨M,0,hm,by omega,by simp,by simp,by simp⟩
  · obtain ⟨r,Z,h₁,h₂,eq,lo,up⟩ := residual (cp.many hd).1 ha hi hm bound
    exact ⟨r,Z,h₁,by omega,eq,lo,up⟩

#print axioms inner_bound
#print axioms choose_offset

theorem inner_identity (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (grid : Coordinates side parent z)
    (off : Offset k d l M r Z) (ts : List ℕ) (len : ts.length = d) (paid : ts.sum = Z)
    {D : ℕ} (hk : 0 < k)
    (eq : allowance k d l + innerSpan side parent z E + M = k*(k-1)+D)
    (delta : 2*(D:ℤ) = imbalance side color parent true * (imbalance side color parent true-1)) :
    2*(moment side parent true (innerRanks z E d l r) + corrections d l ts) =
      2*(k:ℤ)*(k-1)+imbalance side color parent true * (imbalance side color parent true-1) := by
  let S := innerSpan side parent z E
  have he : b₀ d l + q₀ d l + r + S + corrections d l ts = k*(k-1)+D := by
    rw [corrections_sum,len,paid,← eq]
    change _ = q₀ d l*q₀ d l + q₀ d l + d*(4*k+1) + S + M
    rw [← exact_base]
    have := off.exactSum
    nlinarith only [this]
  have target : ((b₀ d l + q₀ d l + r + S + corrections d l ts : ℕ) : ℤ) =
      (k:ℤ)*(k-1)+D := by
    rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
  unfold innerRanks
  rw [← delta,moment_formula hr hd _ _ (scaled grid E)]
  rw [Nat.cast_add,Nat.cast_add] at target
  change 2*((↑(b₀ d l + q₀ d l + r : ℕ) : ℤ) + S + corrections d l ts) = _
  rw [target]
  ring

theorem prepare_inner (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (grid : Coordinates side parent z)
    (hm : 3 ≤ m) (hj : 200 ≤ J) (he : 1 ≤ E)
    (hb : 2000000*J*E ≤ B) (hh : 40*B ≤ h)
    (lower : h+B*m ≤ 64*k) (upper : k ≤ 20*(h+B*m)) :
    ∃ d l M r Z, Copies k h m d ∧ h ≤ 128*l ∧ l ≤ 129*h ∧
      J*q₀ d l ≤ J*k+k ∧ J*k ≤ J*q₀ d l+k ∧ Offset k d l M r Z ∧
      ∀ ts : List ℕ, ts.length = d → ts.sum = Z →
        2*(moment side parent true (innerRanks z E d l r) + corrections d l ts) =
        2*(k:ℤ)*(k-1)+imbalance side color parent true * (imbalance side color parent true-1) := by
  obtain ⟨hl,hu⟩ := imbalance_bound side color parent true
  obtain ⟨D,hD,hD'⟩ := triangular hm hl hu
  obtain ⟨d,l,M,cp,lo,up,hM,bound,eq,hi,hq⟩ :=
    inner_squares hj he hb hh lower upper (inner_bound side grid hm E) hD'
  have large := (Nat.le_mul_of_pos_right (2000000*J) he).trans hb
  have ha : 100*(2*d+1) ≤ k := by
    by_cases hz : d = 0
    · rw [hz]; omega
    · have h' := (cp.many hz).2.2
      rw [Nat.mul_comm (2*d+1)] at h'
      exact (Nat.mul_le_mul_right _ (show 100 ≤ h by omega)).trans h'
  have acc : 200*q₀ d l ≤ 201*k := by
    have := Nat.mul_le_mul_right (q₀ d l-k) hj
    rw [Nat.mul_sub,Nat.mul_sub] at this
    change J*q₀ d l ≤ J*k+k at hi
    omega
  obtain ⟨r,Z,off⟩ := choose_offset cp ha acc hM bound
  exact ⟨d,l,M,r,Z,cp,lo,up,hi,hq,off,
    fun ts len paid => inner_identity hr hd grid off ts len paid (by omega) eq hD⟩

#print axioms inner_identity
#print axioms prepare_inner

end Cut.Join.Grid
