import Cut.JoinLeaf

/-!
Exact choice of the common width. The integer residue is realized by
first moving the distinguished leaf and then translating all principal
indices by a common amount.
-/

namespace Cut.Join.Grid

open G57

variable {m h B L : ℕ}

theorem triangular {Δ : ℤ} (hm : 3 ≤ m) (lo : -(m:ℤ)-1 ≤ Δ) (hi : Δ ≤ (m:ℤ)+1) :
    ∃ d : ℕ, 2*(d:ℤ) = Δ*(Δ-1) ∧ d ≤ 4*m*m := by
  have pos : 0 ≤ Δ*(Δ-1) := by
    by_cases h : 0 < Δ
    · exact mul_nonneg h.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have bound : Δ*(Δ-1) ≤ 4*(m:ℤ)*m := by
    have le : Δ*Δ ≤ ((m:ℤ)+1)*((m:ℤ)+1) := by
      nlinarith only [mul_nonneg (show 0 ≤ (m:ℤ)+1-Δ by omega) (show 0 ≤ (m:ℤ)+1+Δ by omega)]
    have hm' : (3:ℤ) ≤ m := by omega
    nlinarith only [le,lo,hm']
  have even : Δ*(Δ-1) % 2 = 0 := by
    rw [Int.mul_emod]
    have := Int.emod_nonneg Δ (by decide : (2:ℤ) ≠ 0)
    rcases (show Δ % 2 = 0 ∨ Δ % 2 = 1 by omega) with hz | hz
    · rw [hz]; simp
    · rw [show (Δ-1)%2 = 0 by omega]; simp
  refine ⟨(Δ*(Δ-1)/2).toNat,by omega,?_⟩
  have hb : Δ*(Δ-1) ≤ ((4*m*m:ℕ):ℤ) := by simpa using bound
  omega

private theorem round {target allowance M : ℕ} (hm : 3 ≤ M)
    (lo : M*M + 2048*allowance ≤ 2048*target) (hi : target ≤ 12*M*M) :
    ∃ k extra : ℕ, 2 ≤ k ∧ 3 ∣ 2*k-1 ∧ M ≤ 64*k ∧ k ≤ 20*M ∧ extra ≤ 120*M ∧
      target + extra = k*(k-1)+allowance := by
  have existsN : ∃ n : ℕ, target ≤ (3*n+2)*(3*n+1)+allowance := by
    refine ⟨2*M,?_⟩
    nlinarith
  let n := Nat.find existsN
  let k := 3*n+2
  have hk : 2 ≤ k := by unfold k; omega
  have h : target ≤ k*(k-1)+allowance := Nat.find_spec existsN
  have le : k ≤ 20*M := by
    have hn : n ≤ 2*M := Nat.find_min' existsN (by nlinarith)
    unfold k
    omega
  have large : M ≤ 64*k := by
    have h' : target ≤ k*k+allowance :=
      h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.sub_le k 1)) _)
    by_contra hn
    have a : (64*k)*(64*k) < M*M := Nat.mul_self_lt_mul_self (by omega)
    nlinarith
  have excess : k*(k-1)+allowance ≤ target + 6*k := by
    cases hn : n with
    | zero =>
      have : k = 2 := by unfold k; omega
      rw [this]
      omega
    | succ r =>
      have e : ¬target ≤ (3*r+2)*(3*r+1)+allowance :=
        Nat.find_min existsN (m := r) (show r < n by omega)
      have ht : k = 3*r+5 := by unfold k; omega
      rw [ht,show 3*r+5-1 = 3*r+4 by omega]
      nlinarith
  refine ⟨k,k*(k-1)+allowance-target,hk,?_,large,le,by omega,by omega⟩
  exact ⟨2*n+1,by unfold k; omega⟩

theorem choose_width (hh : 3 ≤ h) (hm : 3 ≤ m) (hb : 128 ≤ B)
    (low : B*B*m*m ≤ 512*L) (high : L ≤ 12*(B*B)*m*m) {Δ : ℤ}
    (hl : -(m:ℤ)-1 ≤ Δ) (hu : Δ ≤ (m:ℤ)+1) :
    ∃ k δ shift : ℕ, 2 ≤ k ∧ 3 ∣ 2*k-1 ∧ h+B*m ≤ 64*k ∧ k ≤ 20*(h+B*m) ∧
      δ ≤ B*B*m ∧ shift ≤ 120*h ∧
      2*((h:ℤ)*h+h+2+L+δ+shift) = 2*(k:ℤ)*(k-1)+Δ*(Δ-1) := by
  obtain ⟨d,hd,hd'⟩ := triangular hm hl hu
  have small : 2*d ≤ L := by
    have le : 128*128*m*m ≤ B*B*m*m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hb))
    rw [show 128*128*m*m = 4096*(4*m*m) by ring] at le
    omega
  have lower : (h+B*m)*(h+B*m) + 2048*d ≤ 2048*(h*h+h+2+L) := by
    nlinarith only [sq_nonneg ((h:ℤ) - B*m),small,low]
  have upper : h*h+h+2+L ≤ 12*(h+B*m)*(h+B*m) := by
    calc
      _ ≤ 12*h*h + 12*(B*B)*m*m := Nat.add_le_add (by nlinarith only [hh]) high
      _ ≤ 12*h*h + 12*(B*B)*m*m + 24*h*B*m := Nat.le_add_right _ _
      _ = _ := by ring
  obtain ⟨k,e,hk,hp,lb,ub,he,eq⟩ := round (by omega) lower upper
  let δ := min e (B*B*m)
  let shift := e-δ
  have hs : shift ≤ 120*h := by
    have ha := Nat.mul_le_mul_right (B*m) (show 120 ≤ B by omega)
    rw [← Nat.mul_assoc B B] at ha
    unfold shift δ
    omega
  have hδ : δ + shift = e := by unfold shift δ; omega
  refine ⟨k,δ,shift,hk,hp,lb,ub,min_le_right _ _,hs,?_⟩
  have ht := congrArg (fun x : ℕ => (x:ℤ)) eq
  have hδ' := congrArg (fun x : ℕ => (x:ℤ)) hδ
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_one] at ht hδ'
  nlinarith only [ht,hδ',hd]

#print axioms choose_width

/-- The imbalance may be supplied after choosing the cut and color
classes. The adjusted leaf is the only one omitted from the span estimate. -/
theorem outer_grid {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    {G N K : ℕ} (hm : 3 ≤ m) (hh : 3 ≤ h) (hb : 128 ≤ B) (order : Fintype.card V = N+1)
    (fit : Scale.Fits G B m N h) (hK : K ≤ G*B) :
    ∃ side color cut parent height z v,
      Division (S.lengths e) (S.shape e) (K*h) side color cut ∧
      PairRoots (S.shape e) cut side parent height ∧ Coordinates side parent z ∧
      OuterLeaf side parent v ∧
      (∀ t, 512*(B*B) ≤ t → t ≤ 32*(B*B)*m →
        t*t ≤ 524288*(B*B) * prefixSpan side parent z v (B*B) t) ∧
      ∀ Δ : ℤ, -(m:ℤ)-1 ≤ Δ → Δ ≤ (m:ℤ)+1 →
      ∃ k δ shift : ℕ, 2 ≤ k ∧ 3 ∣ 2*k-1 ∧ h+B*m ≤ 64*k ∧ k ≤ 20*(h+B*m) ∧
        δ ≤ B*B*m ∧ shift ≤ 120*h ∧ Spaced side parent (B*B) (move z v (B*B) δ) ∧
        2*((h:ℤ)*h+h+2+shift+total side parent (move z v (B*B) δ)) =
          2*(k:ℤ)*(k-1)+Δ*(Δ-1) := by
  obtain ⟨side,color,cut,parent,height,z,hd,hr,grid,spans⟩ :=
    grid_at_scale S e hm order fit hK
  obtain ⟨v,hv⟩ := outer_leaf hd hr hm
  have pos := Nat.mul_pos (show 0 < B by omega) (show 0 < B by omega)
  have prefixBound := fun t => spans v (B*B) t pos
  have low := total_lower grid hv hm pos prefixBound
  have high := total_upper grid hv hm (B*B)
  refine ⟨side,color,cut,parent,height,z,v,hd,hr,grid,hv,prefixBound,?_⟩
  intro Δ hl hu
  obtain ⟨k,δ,shift,hk,hp,lb,ub,le,hs,exactSum⟩ := choose_width hh hm hb low high hl hu
  refine ⟨k,δ,shift,hk,hp,lb,ub,le,hs,move_spaced grid hv hm _ _,?_⟩
  rw [move_adjustment grid hv hm,Nat.cast_add]
  omega

#print axioms outer_grid

end Cut.Join.Grid
