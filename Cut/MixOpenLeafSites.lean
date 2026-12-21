import Cut.MixOpenReserve

/-!
For leaf windows, choose the degree and order cutoffs together,
after fixing the required accuracy. No cutoff on the supplied
subtrees depends on the opening size.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset Filter
open scoped Classical

structure LeafSites (T : Tree) (U A F : Finset T.V) (L K d : ℕ)
    (H : Finset T.V) (p : T.V → ℤ) : Prop extends Sites T L H p where
  hubs : U ⊆ H
  inside : H ⊆ F
  first : ∃ v ∈ A, p v = 0
  ranked : Priority A (fun v => T.G.degree v) L p
  high : Priority U (fun v => T.G.degree v) L p
  few : d * H.card < T.size
  light : d * T.mass (H \ U) < T.size
  degrees : ∀ v, v ∉ H → T.G.degree v ≤ K
  components : ∃ f, Split T.R H f K

theorem leaf_sites {T : Tree} {U A F E : Finset T.V} {L K b d : ℕ}
    (l : 0 < L) (allow : Protected T U F K) (sub : A ⊆ U) (supply : A.Nonempty)
    (parity : E ⊆ F) (bound : d ≤ b) (large : 12*b ≤ K)
    (tiny : 4*b*(2*U.card+1+E.card) < T.size)
    (ctrl : ∀ J : Finset T.V, b*J.card < T.size → d*T.mass (J \ U) < T.size) :
    ∃ H p, LeafSites T U A F L K d H p ∧ E ⊆ H := by
  obtain ⟨B,hB,few,split⟩ := allow.cut
  obtain ⟨x,hx⟩ := supply
  obtain ⟨H,p,s,zero,_,u,c,a,h⟩ :=
    place l (stable_closed allow.stable) (sub.trans allow.hubs) allow.hubs
      (fun v => T.G.degree v) (fun v => T.G.degree v) hx (union_subset parity hB)
  obtain ⟨small,parts⟩ := split H u (subset_union_right.trans c)
  have size : b*H.card < T.size := by
    have le : H.card ≤ 2*((2*U.card+1+E.card) + B.card) := by
      have g := s.budget.size
      have := card_union_le E B
      have := card_le_card sub
      omega
    have v := Nat.mul_le_mul_left b le
    rw [Nat.mul_left_comm b 2,Nat.mul_add b] at v
    have w := (Nat.mul_le_mul_right _ large).trans few
    rw [Nat.mul_assoc] at w tiny
    omega
  exact ⟨H,p,⟨s.toSites,u,s.inside,⟨x,hx,zero⟩,a,h,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) size,ctrl H size,small,parts⟩,
    subset_union_left.trans c⟩

theorem leaf_cutoff {T : Family} {B A F E : Sets T} {L k : ℕ}
    (a : Mixed T) (h : Hubs T B) (l : 0 < L)
    (supply : ∀ᶠ i in U, A i ⊆ B i ∧ (A i).Nonempty)
    (free : ∀ᶠ i in U, E i ⊆ F i) (tiny : Tiny (orders T) (counts E))
    (protect : ∀ K, k < K → ∀ᶠ i in U, Protected (T i) (B i) (F i) K)
    (d : ℕ) :
    ∃ K : ℕ, k < K ∧ ∀ᶠ i in U, ∃ H p,
      LeafSites (T i) (B i) (A i) (F i) L K d H p ∧ E i ⊆ H := by
  obtain ⟨b,ctrl⟩ := h.control d
  let c := d + b
  let K := k + 1 + 12*c
  have large : k < K := by unfold K; omega
  have low := (((h.tiny.mul 2).add (a.grows.const 1)).add tiny) (4*c)
  refine ⟨K,large,?_⟩
  refine ((((supply.and free).and low).and ctrl).and (protect K large)).mono ?_
  rintro i ⟨⟨⟨⟨⟨sub,yes⟩,ok⟩,few⟩,control⟩,allow⟩
  apply leaf_sites (b := c) l allow sub yes ok (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) few
  intro J hJ
  exact control _ (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left b d)) hJ)

#print axioms leaf_cutoff

end Cut.MixOpen
