import Cut.MixOpenSparse

/-!
Translate a family of free neighbors into menus indexed by local
deficit. A family can serve every deficit, provided the proposed
labels that remain available are counted separately for each.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Free (T : Tree) (P : Finset T.V) (p : T.V → ℤ)
    (X S M : ℕ) (I : Finset ℕ) (v : ℕ → T.V) (y : ℕ → ℕ) : Prop where
  indices : Set.InjOn v I
  depths : Set.InjOn y I
  early : ∀ i ∈ I, 5*y i < S
  free : ∀ i ∈ I, v i ∉ P
  apart : ∀ i ∈ I, ∀ j ∈ I, ¬ T.G.Adj (v i) (v j)
  neighbor : ∀ i ∈ I, ∃ x ∈ P, T.G.Adj (v i) x ∧ p x = lastAt X S M (y i) ∧
    ∀ z ∈ P, T.G.Adj (v i) z → z = x

def bid (X S y j : ℕ) : ℤ := (S : ℤ)+j-y-X

variable {T : Tree} {P : Finset T.V} {p : T.V → ℤ}
    {L X S M : ℕ} {I : Finset ℕ} {v : ℕ → T.V} {y : ℕ → ℕ}

theorem Free.menu (w : Free T P p X S M I v y) (small : 4*X ≤ S)
    (room : 6*S < M) (J : ℕ → Finset ℕ)
    (ok : ∀ j ≤ S/10, S/(200*L) ≤ (J j).card ∧ J j ⊆ I ∧
      ∀ i ∈ J j, bid X S (y i) j ∉ P.image p) :
    ∃ A z, Menu T P p M S L A z ∧ ∀ j ≤ S/10, A j ⊆ I.image v := by
  have back (x) (hx : x ∈ I.image v) := mem_image.mp hx
  choose! f hit eq using back
  have inv (i) (hi : i ∈ I) : f (v i) = i :=
    w.indices (hit _ (mem_image_of_mem _ hi)) hi (eq _ (mem_image_of_mem _ hi))
  let A (j) := (J j).image v
  let z (j x) := bid X S (y (f x)) j
  have sub (j) (hj : j ≤ S/10) : A j ⊆ I.image v := image_mono _ (ok j hj).2.1
  have value (j) (hj : j ≤ S/10) (i) (hi : i ∈ J j) :
      z j (v i) = bid X S (y i) j := by unfold z; rw [inv _ ((ok j hj).2.1 hi)]
  refine ⟨A,z,⟨?_,?_,?_,?_,?_,?_⟩,sub⟩
  · intro j hj
    have inj : Set.InjOn v (J j) :=
      fun _ a _ b => w.indices ((ok j hj).2.1 a) ((ok j hj).2.1 b)
    unfold A
    rw [card_image_of_injOn inj]
    exact (ok j hj).1
  · intro j hj x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp (sub j hj hx)
    exact w.free _ m
  · intro j hj k hk x hx z hz
    obtain ⟨i,m,rfl⟩ := mem_image.mp (sub j hj hx)
    obtain ⟨l,n,rfl⟩ := mem_image.mp (sub k hk hz)
    exact w.apart _ m _ n
  · intro j hj x hx t ht e
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    obtain ⟨l,n,rfl⟩ := mem_image.mp ht
    rw [value j hj _ m,value j hj _ n,bid,bid] at e
    apply congrArg v
    exact w.depths ((ok j hj).2.1 m) ((ok j hj).2.1 n) (by omega)
  · intro j hj x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    rw [value j hj _ m]
    have := w.early _ ((ok j hj).2.1 m)
    exact ⟨by unfold bid; omega,by unfold bid; omega,(ok j hj).2.2 i m⟩
  intro j hj x hx
  obtain ⟨i,m,rfl⟩ := mem_image.mp hx
  obtain ⟨t,here,edge,val,uniq⟩ := w.neighbor _ ((ok j hj).2.1 m)
  refine ⟨t,here,edge,?_,uniq⟩
  rw [value j hj _ m,val,lastAt,bid]
  omega

#print axioms Free.menu

end Cut.MixOpen
