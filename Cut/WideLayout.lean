import Cut.JoinBoth

/-!
The initial placement only uses the two list sizes at each end.
We first allocate the offset for the actual order, then put the
lists around a temporary gap of h passes. This keeps the earlier
placement theorem applicable for arbitrary reciprocal scales.
-/

namespace Cut.Join.Grid

open G57

variable {G B N m h K J E g k n₁ n₂ A : ℕ}

theorem scale_bounds (fit : Scale.Fits G B m N h) (large : 10^7 ≤ G) (hh : 3 ≤ h)
    (lo : h+B*m ≤ 64*k) (hi : k ≤ 20*(h+B*m)) :
    N ≤ 128*G*k*h ∧ 4*k*h ≤ N ∧ 10^7*(h*(h+B*m)) ≤ N := by
  have lb : 10^7*(h*(h+B*m)) ≤ N := (Nat.mul_le_mul_right _ large).trans fit.lower
  refine ⟨?_,?_,lb⟩
  · have := Nat.mul_le_mul_left (2*G) (Nat.mul_le_mul_left h lo)
    linarith only [this,Scale.upper_twice fit hh]
  · linarith only [Nat.mul_le_mul_left h hi,lb,Nat.zero_le (h*(h+B*m))]

theorem opening_size {F v s U V : ℕ} {Δ : ℤ} (sizes : Sizes k F s U V Δ)
    (span : F ≤ 131*(h*k) + 2*(h*(h+B*m)))
    (hh : 1000000 ≤ h) (hi : k ≤ 20*(h+B*m)) (hv : v ≤ 2*k) :
    U+v+(V+v) ≤ 6000*(h*(h+B*m)) := by
  linarith only [sizes.bound,span,Nat.mul_le_mul_right k hh,Nat.mul_le_mul_left h hi,
    hv,Nat.zero_le (h*(h+B*m)),Nat.zero_le k]

theorem temporary_order (hk : 2 ≤ k) (hh : 3 ≤ h) (lo : h+B*m ≤ 64*k)
    (used : n₁+n₂ ≤ 12000*(h*(h+B*m))) :
    ∃ M, n₁ + 2*h*(2*k-1) + (n₂ + 2*0*(2*k-1)) = M+1 ∧
      M ≤ 1280000000*k*h ∧ k*h ≤ 2*(M+1-n₁-n₂) := by
  have l := Nat.mul_le_mul_left h (show k ≤ 2*k-1 by omega)
  have u := Nat.mul_le_mul_left h (show 2*k-1 ≤ 2*k by omega)
  have pos : 0 < k*h := by positivity
  have hp := Nat.mul_le_mul_left h lo
  let M := n₁ + 2*h*(2*k-1) + n₂ - 1
  have total : n₁ + 2*h*(2*k-1) + n₂ = M+1 := by
    have : 0 < 2*h*(2*k-1) := Nat.mul_pos (by omega) (by omega)
    unfold M
    omega
  refine ⟨M,by simpa using total,?_,?_⟩
  · linarith only [total,u,used,hp,pos]
  · rw [← total]
    rw [show 2*h*(2*k-1) = 2*(h*(2*k-1)) by ring,Nat.mul_comm k h]
    omega

theorem prepare_wide {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    (hm : 3 ≤ m) (b : Bands K J B E h) (hg : 0 < g) (he : g ≤ E)
    (order : Fintype.card V = N+1) (fit : Scale.Fits G B m N h) (large : 10^7 ≤ G) :
    ∃ (M : ℕ) (I : Initial (S.lengths e) (S.shape e) K J B E h g M) (A : ℕ),
      I.n₁ + 2*A*(2*I.k-1) + (I.n₂ + 2*0*(2*I.k-1)) = N+1 ∧
      I.n₁ + I.n₂ ≤ 12000*(h*(h+B*m)) := by
  have hh := b.large_height
  have hj := b.large
  have hb := b.large_unit
  obtain ⟨side,color,cut,parent,height,z,v,k,δ,shift,hd,hr,grid,leaf,initial,hk,hp,lb,ub,le,
    hs,sp,eq⟩ := outer_moment S e hm (by omega) (by omega) order fit
      (b.at_scale.trans (Nat.mul_le_mul_right B large))
  obtain ⟨short,n,name,split,small,long,found⟩ := enumerate_chains hd
  have sel : Selection (S.lengths e) (S.shape e) (K*h) side color cut short n name :=
    ⟨hd,split,small,long,found⟩
  obtain ⟨d,l,r,es,inner⟩ :=
    prepare_exceptions hr hd grid hm hj hg he b.unit b.height lb ub
  have tiny := grid_small hj b.unit lb
  have few : 5000000*m ≤ k := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ b.pos)).trans tiny
  have sn := split.length_eq
  rw [List.length_append,List.length_map,List.length_range,List.length_finRange] at sn
  obtain ⟨i,hi,_⟩ := found
  let T₁ := anchor h shift B m
  let T₂ := b₀ d l+6*k
  obtain ⟨a₁,a₂⟩ := imbalance_bound side color parent false
  obtain ⟨b₁,b₂⟩ := imbalance_bound side color parent true
  obtain ⟨U₁,V₁,s₁⟩ := initial_sizes hm few a₁ a₂ (b.room (T := T₁) (v := 0) ub)
    (s := n) (by omega) (by omega)
  obtain ⟨U₂,V₂,s₂⟩ := initial_sizes hm few b₁ b₂ (b.room (T := T₂) (v := 0) ub)
    (s := d+1) (by omega) (by have := inner.copies.small; omega)
  have old₁ := b.outer_stop ub (v := 0) (by omega) hs
  have old₂ := b.inner_stop lb ub inner.near₁ inner.high
  have total₁ := fun {v : ℕ} (hv : v ≤ 2*k) =>
    opening_size s₁ (old₁.trans (Nat.le_add_left _ _)) hh ub hv
  have total₂ := opening_size s₂ (old₂.trans (Nat.le_add_right _ _)) hh ub (v := 0) (by omega)
  have space := (scale_bounds fit large (by omega) lb ub).2.2
  have par := order_parity hr hd (S.rooted e) ((S.order_eq e).trans order) s₁.balance s₂.balance
  obtain ⟨offset,A,hoff,total⟩ := adjust_order (p := 2*k-1) (by omega)
    (by have := total₁ (v := 0) (by omega); omega) par
  have used : U₁+offset+(V₁+offset)+(U₂+V₂) ≤ 12000*(h*(h+B*m)) := by
    have := total₁ (v := offset) (by omega)
    omega
  obtain ⟨M,half,size,rest⟩ := temporary_order hk (by omega) lb used
  let u : Layout (2*k-1) M (U₁+offset+(V₁+offset)) (U₂+V₂) h 0 :=
    ⟨U₁+offset,V₁+offset,V₂,U₂,rfl,Nat.add_comm _ _,by have := s₁.room; omega,s₂.room,
      half,by omega⟩
  let I : Initial (S.lengths e) (S.shape e) K J B E h g M :=
    ⟨side,color,cut,short,n,name,parent,height,z,v,k,δ,shift,d,l,r,es,offset,_,_,h,u,
      sel,hr,grid,leaf,initial,hk,hp,lb,ub,le,hs,sp,eq,inner,hoff,s₁.shift offset,s₂,size,rest⟩
  refine ⟨M,I,A,?_,used⟩
  change U₁+offset+(V₁+offset) + 2*A*(2*k-1) + (U₂+V₂+2*0*(2*k-1)) = N+1
  rw [show 2*A*(2*k-1) = 2*(2*k-1)*A by ring]
  simp only [Nat.mul_zero,Nat.zero_mul]
  omega

#print axioms scale_bounds
#print axioms prepare_wide

end Cut.Join.Grid
