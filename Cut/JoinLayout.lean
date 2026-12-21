import Cut.JoinParity
import Cut.JoinSelection

/-!
Select the remaining offset and allocate the lists used in the joining
lemma. The construction of the prescribed positions may be carried out
after this choice.
-/

namespace Cut.Join.Grid

open G57

variable {m q N k B h U₁ V₁ U₂ V₂ : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height : Principal m → ℕ}

theorem order_parity (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (root : p.Rooted) (order : L.order = N+1)
    (outer : (U₁:ℤ)-V₁ = k-1 + imbalance side color parent false)
    (inner : (U₂:ℤ)-V₂ = k-1 + imbalance side color parent true) :
    (U₁+V₁+(U₂+V₂)) % 2 = (N+1) % 2 := by
  have := opening_parity hr hd root order
  omega

theorem total_size (fit : Scale.Fits (10^7) B m N h) (hh : 3 ≤ h)
    (lower : h+B*m ≤ 64*k) (upper : k ≤ 20*(h+B*m)) :
    N ≤ 1280000000*k*h ∧ 4*k*h ≤ N := by
  constructor
  · calc
      _ ≤ 2*10^7*(h*(h+B*m)) := Scale.upper_twice fit hh
      _ ≤ 2*10^7*(h*(64*k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower)
      _ = _ := by ring
  · calc
      _ ≤ 4*(20*(h+B*m))*h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = 80*(h*(h+B*m)) := by ring
      _ ≤ 10^7*(h*(h+B*m)) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := fit.lower

theorem choose_layout (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (root : p.Rooted) (order : L.order = N+1)
    (fit : Scale.Fits (10^7) B m N h) (hh : 3 ≤ h) (hk : 2 ≤ k)
    (lower : h+B*m ≤ 64*k) (upper : k ≤ 20*(h+B*m))
    (outer : (U₁:ℤ)-V₁ = k-1 + imbalance side color parent false)
    (inner : (U₂:ℤ)-V₂ = k-1 + imbalance side color parent true)
    (a : 2*k-1 ≤ U₁) (b : 2*k-1 ≤ U₂)
    (size₁ : 4*(U₁+V₁+2*(2*k-1)) ≤ N) (size₂ : 4*(U₂+V₂) ≤ N) :
    ∃ (v n₁ n₂ t : ℕ) (u : Layout (2*k-1) N n₁ n₂ t 0),
      v < 2*k-1 ∧ u.U false = U₁+v ∧ u.V false = V₁+v ∧
      u.U true = U₂ ∧ u.V true = V₂ ∧
      N ≤ 1280000000*k*h ∧ k*h ≤ 2*(N+1-n₁-n₂) := by
  have hp := order_parity hr hd root order outer inner
  obtain ⟨v,t,hv,he⟩ := adjust_order (p := 2*k-1) (by omega) (by omega) hp
  obtain ⟨size,space⟩ := total_size fit hh lower upper
  rw [Nat.mul_assoc 4 k h] at space
  have h : (U₁+v+(V₁+v)) + 2*t*(2*k-1) + (U₂+V₂+2*0*(2*k-1)) = N+1 := by
    rw [show 2*t*(2*k-1) = 2*(2*k-1)*t by ring]
    simp only [Nat.mul_zero,Nat.zero_mul]
    omega
  exact ⟨v,U₁+v+(V₁+v),U₂+V₂,t,
    ⟨U₁+v,V₁+v,V₂,U₂,rfl,Nat.add_comm _ _,by omega,b,h,by omega⟩,
    hv,rfl,rfl,rfl,rfl,size,by omega⟩

#print axioms order_parity
#print axioms choose_layout

/-- The order bounds for the old lists are the last inputs needed to
allocate the final labels. The initial data of the cut and the outer
grid are independent of those bounds. -/
theorem prepare_outer {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    {K : ℕ} (hm : 3 ≤ m) (hh : 3 ≤ h) (hb : 128 ≤ B) (order : Fintype.card V = N+1)
    (fit : Scale.Fits (10^7) B m N h) (hK : K ≤ 10^7*B) :
    ∃ side color cut short n name parent height z v k δ shift,
      Selection (S.lengths e) (S.shape e) (K*h) side color cut short n name ∧
      PairRoots (S.shape e) cut side parent height ∧ Coordinates side parent z ∧
      OuterLeaf side parent v ∧
      (∀ t, 512*(B*B) ≤ t → t ≤ 32*(B*B)*m →
        t*t ≤ 524288*(B*B) * prefixSpan side parent z v (B*B) t) ∧
      2 ≤ k ∧ 3 ∣ 2*k-1 ∧ h+B*m ≤ 64*k ∧ k ≤ 20*(h+B*m) ∧
      δ ≤ B*B*m ∧ shift ≤ 120*h ∧ Spaced side parent (B*B) (move z v (B*B) δ) ∧
      let Δ₁ := imbalance side color parent false
      let Δ₂ := imbalance side color parent true
      let rank := fun x => (h*h+h+2+shift) + move z v (B*B) δ x
      2 * moment side parent false rank = 2*(k:ℤ)*(k-1) + Δ₁*(Δ₁-1) ∧
      (Δ₁+Δ₂) % 2 = ((N:ℤ)+1) % 2 ∧
      ∀ U₁ V₁ U₂ V₂ : ℕ, (U₁:ℤ)-V₁ = k-1+Δ₁ → (U₂:ℤ)-V₂ = k-1+Δ₂ →
        2*k-1 ≤ U₁ → 2*k-1 ≤ U₂ → 4*(U₁+V₁+2*(2*k-1)) ≤ N → 4*(U₂+V₂) ≤ N →
        ∃ (offset n₁ n₂ t : ℕ) (u : Layout (2*k-1) N n₁ n₂ t 0),
          offset < 2*k-1 ∧ u.U false = U₁+offset ∧ u.V false = V₁+offset ∧
          u.U true = U₂ ∧ u.V true = V₂ ∧
          N ≤ 1280000000*k*h ∧ k*h ≤ 2*(N+1-n₁-n₂) := by
  obtain ⟨side,color,cut,parent,height,z,v,k,δ,shift,hd,hr,grid,leaf,initial,hk,hp,lb,ub,le,
    hs,sp,eq⟩ := outer_moment S e hm hh hb order fit hK
  obtain ⟨short,n,name,split,small,long,found⟩ := enumerate_chains hd
  have root := S.rooted e
  have size := (S.order_eq e).trans order
  exact ⟨side,color,cut,short,n,name,parent,height,z,v,k,δ,shift,⟨hd,split,small,long,found⟩,
    hr,grid,leaf,initial,hk,hp,lb,ub,le,hs,sp,eq,opening_parity hr hd root size,
    fun _ _ _ _ => choose_layout hr hd root size fit hh hk lb ub⟩

#print axioms prepare_outer

end Cut.Join.Grid
