import Cut.JoinOrders

/-!
A common starting configuration. All parameters of the two openings
and of the intervening space are chosen from the scale and the tree.
The remaining geometric choices are the prescribed paths and the
boundaries for the covers.
-/

namespace Cut.Join.Grid

open G57

variable {m E B J K k h d l v T F s U V N g : ℕ}

theorem Bands.room (b : Bands K J B E h) (hk : k ≤ 20*(h+B*m)) :
    2*k ≤ stop h B m E K J T v := by
  have := Nat.mul_le_mul_right (h+B*m) b.large
  unfold stop
  omega

structure Initial (L : ChainLengths m) (p : SkeletonShape m) (K J B E h g N : ℕ) where
  side : Principal m → Bool
  color : Principal m → Bool
  cut : Fin m
  short : List (Fin m)
  n : ℕ
  name : ℕ → Fin m
  parent : Principal m → Principal m
  height : Principal m → ℕ
  z : Principal m → ℕ
  v : Principal m
  k : ℕ
  δ : ℕ
  shift : ℕ
  d : ℕ
  l : ℕ
  r : ℕ
  es : List Exception
  offset : ℕ
  n₁ : ℕ
  n₂ : ℕ
  t : ℕ
  u : Layout (2*k-1) N n₁ n₂ t 0
  selected : Selection L p (K*h) side color cut short n name
  roots : PairRoots p cut side parent height
  coords : Coordinates side parent z
  leaf : OuterLeaf side parent v
  partialSpan : ∀ a, 512*(B*B) ≤ a → a ≤ 32*(B*B)*m →
    a*a ≤ 524288*(B*B) * prefixSpan side parent z v (B*B) a
  wide : 2 ≤ k
  pieces : 3 ∣ 2*k-1
  lower : h+B*m ≤ 64*k
  upper : k ≤ 20*(h+B*m)
  moved : δ ≤ B*B*m
  translated : shift ≤ 120*h
  spaced : Spaced side parent (B*B) (move z v (B*B) δ)
  outer : 2 * moment side parent false
    (fun x => (h*h+h+2+shift) + move z v (B*B) δ x) =
    2*(k:ℤ)*(k-1) + imbalance side color parent false*(imbalance side color parent false-1)
  inner : Inner side color parent z J E g h k d l r es
  adjust : offset < 2*k-1
  outerSize : Sizes k (stop h B m E K J (anchor h shift B m) offset)
    n (u.U false) (u.V false) (imbalance side color parent false)
  innerSize : Sizes k (stop h B m E K J (b₀ d l+6*k) 0)
    (d+1) (u.U true) (u.V true) (imbalance side color parent true)
  bound : N ≤ 1280000000*k*h
  space : k*h ≤ 2*(N+1-n₁-n₂)

theorem prepare_both {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    (hm : 3 ≤ m) (b : Bands K J B E h) (hg : 0 < g) (he : g ≤ E)
    (order : Fintype.card V = N+1) (fit : Scale.Fits (10^7) B m N h) :
    Nonempty (Initial (S.lengths e) (S.shape e) K J B E h g N) := by
  have hh := b.large_height
  have hj := b.large
  have hb := b.large_unit
  obtain ⟨side,color,cut,short,n,name,parent,height,z,v,k,δ,shift,
    sel,hr,grid,leaf,initial,hk,hp,lb,ub,le,hs,sp,eq,_,alloc⟩ :=
    prepare_outer S e hm (by omega) (by omega) order fit b.at_scale
  obtain ⟨d,l,r,es,inner⟩ :=
    prepare_exceptions hr sel.toDivision grid hm hj hg he b.unit b.height lb ub
  have tiny := grid_small hj b.unit lb
  have few : 5000000*m ≤ k := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ b.pos)).trans tiny
  have sn := sel.split.length_eq
  rw [List.length_append,List.length_map,List.length_range,List.length_finRange] at sn
  obtain ⟨i,hi,_⟩ := sel.found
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
  have total₁ := b.old_room fit ub (F := stop h B m E K J T₁ 0)
    (old₁.trans (Nat.le_add_left _ _))
  have total₂ := b.old_room fit ub (F := stop h B m E K J T₂ 0)
    (old₂.trans (Nat.le_add_right _ _))
  have size₁ : 4*(U₁+V₁+2*(2*k-1)) ≤ N := by have := s₁.bound; omega
  have size₂ : 4*(U₂+V₂) ≤ N := by have := s₂.bound; omega
  obtain ⟨offset,n₁,n₂,t,u,hoff,u₁,v₁,u₂,v₂,size,space⟩ :=
    alloc U₁ V₁ U₂ V₂ s₁.balance s₂.balance s₁.room s₂.room size₁ size₂
  refine ⟨⟨side,color,cut,short,n,name,parent,height,z,v,k,δ,shift,d,l,r,es,offset,n₁,n₂,t,u,
    sel,hr,grid,leaf,initial,hk,hp,lb,ub,le,hs,sp,eq,inner,hoff,?_,?_,size,space⟩⟩
  · rw [u₁,v₁]
    exact s₁.shift offset
  · rw [u₂,v₂]
    exact s₂

#print axioms prepare_both

end Cut.Join.Grid
