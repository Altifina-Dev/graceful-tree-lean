import Cut.MixOpenTrackTips

/-!
For the forest the offered labels never meet a fixed label,
so the same set of vertices works for every deficit.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H P : Finset T.V} {p q : T.V → ℤ}
    {L G D t y X S M : ℕ} {z w a b : ℕ → T.V} {E : Finset Scan.Pair} {r : ℕ → ℕ}

theorem Free.all {I : Finset ℕ} {v : ℕ → T.V} {d : ℕ → ℕ}
    (h : Free T P q X S M I v d) (small : 2*X ≤ S)
    (room : 6*S < M) (many : S/(200*L) ≤ I.card)
    (ok : ∀ j ≤ S/10, ∀ i ∈ I, bid X S (d i) j ∉ P.image q) :
    ∃ f, Menu T P q M S L (fun _ => I.image v) f := by
  have pick (x) (hx : x ∈ I.image v) := mem_image.mp hx
  choose! g hit eq using pick
  have inv (i) (hi : i ∈ I) : g (v i) = i :=
    h.indices (hit _ (mem_image_of_mem _ hi)) hi (eq _ (mem_image_of_mem _ hi))
  let f (j : ℕ) (x : T.V) := bid X S (d (g x)) j
  have bill (j i) (hi : i ∈ I) : f j (v i) = bid X S (d i) j := by
    unfold f
    rw [inv _ hi]
  refine ⟨f,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    exact many.trans (card_image_of_injOn h.indices).symm.le
  · intro j hj x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    exact h.free _ m
  · intro j hj k hk x hx u hu
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    obtain ⟨l,n,rfl⟩ := mem_image.mp hu
    exact h.apart _ m _ n
  · intro j hj x hx u hu e
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    obtain ⟨l,n,rfl⟩ := mem_image.mp hu
    rw [bill j _ m,bill j _ n,bid,bid] at e
    exact congrArg v (h.depths m n (by omega))
  · intro j hj x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    rw [bill j _ m]
    have := h.early _ m
    exact ⟨by unfold bid; omega,by unfold bid; omega,ok j hj i m⟩
  intro j hj x hx
  obtain ⟨i,m,rfl⟩ := mem_image.mp hx
  obtain ⟨u,here,edge,val,uniq⟩ := h.neighbor _ m
  refine ⟨u,here,edge,?_,uniq⟩
  rw [bill j _ m,val,lastAt,bid]
  omega

theorem ScanRows.menu (v : ScanRows T H p L t z w E r a b)
    (c : Tracks T H L G D t z) (s : Scanned T L G t y z E r)
    (e : Twigs T L t z w)
    (coord : Coords T (L*t) (L*t+y) M (forestL T H p (L*t))
      (forestR (L*t) E r) a b q)
    (d : Diagram (L*t) (L*t+y) (forestL T H p (L*t)) (forestR (L*t) E r)
      (Scan.path L (L*t) r ∪ E))
    (small : ∀ u ∈ H, 20*p u ≤ (↑(L*t) : ℤ)) (room : 6*(L*t+y) < M) :
    ∃ f, Menu T (forestP T H p (L*t) E r a b) q M (L*t+y) L
      (fun _ => (range (t/10)).image (tip T z L)) f := by
  have lim := s.limits c.big
  have ahead := s.ahead
  have h := v.free c s e coord
  apply h.all (by omega) room
  · rw [card_range]
    rw [show 200*L = 20*L*10 by ring,← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    have big := c.big
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 20*L by omega)
    have := Nat.mul_div_le (L*t+y) (20*L)
    rw [mul_assoc] at this
    rw [mul_assoc,mul_assoc]
    omega
  intro j hj i hi hit
  have low := h.early _ hi
  obtain ⟨u,hu,eq⟩ := mem_image.mp hit
  unfold bid at eq
  rcases mem_union.mp hu with left|right
  · obtain ⟨k,m,rfl⟩ := mem_image.mp left
    rw [coord.left _ m,firstAt] at eq
    rcases mem_union.mp m with a|a
    · have := mem_range.mp a
      omega
    obtain ⟨v,hv,rfl⟩ := mem_image.mp a
    have := small v hv
    unfold slot at eq
    omega
  obtain ⟨k,m,rfl⟩ := mem_image.mp right
  rw [coord.right _ m,lastAt] at eq
  have := d.right _ m
  omega

#print axioms ScanRows.menu

end Cut.MixOpen
