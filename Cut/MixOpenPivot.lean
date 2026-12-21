import Cut.MixOpenLater

/-!
Choose the parity cost before fixing the accuracy, opening width
or site spacing. Rare even vertices are requested at the sites.
In the other case a bounded even vertex is left off the opening.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset Filter
open scoped Classical
noncomputable section

def ParityPool (T : Family) (E : Sets T) (d : ℕ) :=
  Tiny (orders T) (counts E) ∧ 3 ≤ d ∧
  ∀ᶠ i in U, ∀ H, E i ⊆ H → Parity (T i) H d

theorem parity_pool {T : Family} (a : Mixed T) :
    ∃ E d, ParityPool T E d ∧ ∀ i, E i = ∅ ∨ E i = evens (T i) := by
  rcases tiny_or_linear (orders T) (fun i => (evens (T i)).card) with tiny|⟨c,many⟩
  · exact ⟨fun i => evens (T i),3,
      ⟨tiny,le_rfl,Eventually.of_forall (fun _ _ h => .inl h)⟩,fun _ => .inr rfl⟩
  refine ⟨fun _ => ∅,4*(c+1),⟨?_,by omega,many.mono ?_⟩,fun _ => .inl rfl⟩
  · simpa only [counts,card_empty] using a.grows.const 0
  intro i hi H _
  apply Or.inr
  apply bounded_evens
  exact hi.trans (Nat.mul_le_mul_right _ (by omega))

variable {T : Tree} {H P J : Finset T.V} {p q : T.V → ℤ}
    {X S M L d : ℕ}

theorem Sites.even (h : Sites T L H p) (e : 2 ∣ L) (x) (hx : x ∈ H) : 2 ∣ p x := by
  have div : (2 : ℤ) ∣ (L : ℤ) := by exact_mod_cast e
  exact (div.trans (dvd_pow_self _ (by decide : 3 ≠ 0))).trans (h.range _ hx).2.2

theorem pivot (h : Sites T L H p) (e : 2 ∣ L)
    (w : Frame T H P q X S M) (old : Set.EqOn q p H)
    (shift : 2 ∣ X) (parity : Parity T H d) (small : d*(P.card+J.card) < T.size) :
    ∃ V, V.card ≤ 1 ∧ Disjoint V (P ∪ J) ∧ Saved (⟨P,q⟩ : Board T) false X d V := by
  rcases parity with all|many
  · refine ⟨∅,by simp,disjoint_empty_left _,.inl ⟨rfl,rfl,?_⟩⟩
    intro x hx
    have m := all (mem_filter.mpr ⟨mem_univ _,hx⟩)
    have div : (2 : ℤ) ∣ (X : ℤ) := by exact_mod_cast shift
    refine ⟨w.old m,?_⟩
    change (q x + X) % 2 = 0
    rw [old m]
    exact Int.emod_eq_zero_of_dvd (dvd_add (h.even e _ m) div)
  have no : ¬ toggle T d ⊆ P ∪ J := by
    intro le
    exact small.not_ge (many.trans (Nat.mul_le_mul_left _
      ((card_le_card le).trans (card_union_le _ _))))
  obtain ⟨x,hx,out⟩ := not_subset.mp no
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  have sm : T.G.degree x ≤ d := le_of_not_gt (fun u => n (T.mem_high.mpr u))
  refine ⟨{x},by simp,disjoint_singleton_left.mpr out,.inr ⟨x,rfl,sm,?_⟩⟩
  have := (mem_filter.mp m).2
  simp only [factor,Bool.false_eq_true,↓reduceIte]
  omega

def hold (H : Finset T.V) (f : T.V → T.V) (V : Finset T.V) :=
  V.biUnion (fun x => piece H univ f (f x))

variable {f : T.V → T.V} {K : ℕ} {V : Finset T.V}

theorem hold_card (a : Split T.R H f K) (few : V.card ≤ 1) :
    (hold (T := T) H f V).card ≤ K := by
  apply (card_biUnion_le_card_mul V _ K (fun x _ => a.size (f x))).trans
  exact (Nat.mul_le_mul_right _ few).trans (one_mul K).le

theorem hold_member (a : Disjoint V H) : V ⊆ hold (T := T) H f V := by
  intro x hx
  exact mem_biUnion.mpr ⟨_,hx,mem_piece.mpr ⟨mem_univ _,disjoint_left.mp a hx,rfl⟩⟩

theorem hold_step (a : Split T.R H f K) {x y : T.V}
    (m : x ∈ hold (T := T) H f V) (n : y ∉ H) (e : T.G.Adj x y) :
    y ∈ hold (T := T) H f V := by
  obtain ⟨v,hv,m⟩ := mem_biUnion.mp m
  obtain ⟨_,p,q⟩ := mem_piece.mp m
  rw [← T.based.graph] at e
  exact mem_biUnion.mpr ⟨_,hv,mem_piece.mpr
    ⟨mem_univ _,n,(a.parts x y p n e).symm.trans q⟩⟩

#print axioms parity_pool
#print axioms pivot

end
end Cut.MixOpen
