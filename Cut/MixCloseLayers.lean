import Cut.MixCloseOrder

/-!
The degree bound on the exceptional layers may be large.
Only the initial middle expenditure is relevant there. After
these layers, the smaller bound d suffices through the pivot.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

def layerCap (B : Board T) (M Δ : ℕ) (L : Finset T.V) (marked : Finset Asset) :=
  (B.midSpent M marked).card + (Δ+1)*L.card

def finalCap (B : Board T) (M Δ d : ℕ) (L U : Finset T.V) (marked : Finset Asset) :=
  (B.spent marked).card + 5*missed B M (limit M) + (Δ+1)*L.card + 4*U.card + (d+1)

variable {B C D : Board T} {A : ℕ → Finset T.V} {path : Bool} {W F : Finset (Window T)}
  {X S M Δ d cap n : ℕ} {marked : Finset Asset} {L U V : Finset T.V}

theorem MiddleLists.mono (a : MiddleLists M d cap marked) (le : n ≤ cap) :
    MiddleLists M d n marked :=
  fun i hi => (Nat.mul_le_mul_left _ le).trans_lt (a i hi)

theorem Plan.layers (q : Plan B path W X S Δ d A L U V) (p : Pending B path W)
    (a : Progress B C path W F M S (limit M) A marked) (h : C.Sound X S M)
    (m : 1 ≤ M) (narrow : 10*S ≤ M) (small : 3 ≤ d)
    (layers : L.Nonempty → MiddleLists M Δ (layerCap B M Δ L marked) marked)
    (many : MiddleLists M d (finalCap B M Δ d L U marked) marked) :
    ∃ D, Grown C D X S M (L ∪ U) ((Δ+1)*L.card + 4*U.card) := by
  have one : ∃ E, Grown C E X S M L ((Δ+1)*L.card) := by
    rcases L.eq_empty_or_nonempty with nil|some
    · rw [nil]
      exact ⟨_,.refl h _⟩
    have leaf : path = false := by
      cases path
      · rfl
      exact (some.ne_empty (q.layer rfl)).elim
    exact grow h m narrow (q.high_order C) le_rfl
      (Nat.add_le_add_right (card_le_card (a.middle leaf)) _) (layers some)
  obtain ⟨E,e⟩ := one
  have fit : (E.midSpent M marked).card + (3+1)*U.card ≤ finalCap B M Δ d L U marked := by
    have := (E.midSpent_le M marked).trans ((a.spent.trans e.spent).spending marked)
    unfold finalCap
    omega
  obtain ⟨D,g⟩ := grow e.sound m narrow (q.order p a e) small fit many
  exact ⟨D,e.trans g⟩

theorem Saved.place (saved : Saved B path X d V) (old : C.Extends B)
    (h : C.Sound X S M) (m : 1 ≤ M) (narrow : 10*S ≤ M)
    (clear : Disjoint V C.P) (fit : (C.midSpent M marked).card ≤ cap)
    (many : MiddleLists M d cap marked) :
    ∃ D, Grown C D X S M V (d+1) ∧ D.Parity path X S M := by
  rcases V.eq_empty_or_nonempty with nil|some
  · have par := saved.none nil old S M
    rw [nil]
    exact ⟨_,.refl h _,par⟩
  rcases saved with ⟨nil,_⟩|⟨x,rfl,deg,odd⟩
  · exact (some.ne_empty nil).elim
  have no := disjoint_left.mp clear (mem_singleton_self _)
  obtain ⟨bit,ok,par⟩ := pivot no odd X S M
  obtain ⟨z,hz,s,rise⟩ := middle_pick h m narrow no ((near_degree ..).trans deg) le_rfl ok fit many
  exact ⟨_,⟨Board.put_extends no z,s,by simp [Board.put],rise⟩,par _ hz⟩

theorem Plan.middle (q : Plan B path W X S Δ d A L U V) (p : Pending B path W)
    (a : Progress B C path W F M S (limit M) A marked) (h : C.Sound X S M)
    (m : 1 ≤ M) (narrow : 10*S ≤ M) (small : 3 ≤ d)
    (layers : L.Nonempty → MiddleLists M Δ (layerCap B M Δ L marked) marked)
    (many : MiddleLists M d (finalCap B M Δ d L U marked) marked) :
    ∃ D, D.Sound X S M ∧ D.Extends B ∧ Pending D path F ∧ D.P ∪ holes path F = univ ∧
      D.Long M ∧ D.Parity path X S M ∧ (D.spent marked).card ≤ finalCap B M Δ d L U marked := by
  obtain ⟨E,e⟩ := q.layers p a h m narrow small layers many
  have fit : (E.midSpent M marked).card ≤ finalCap B M Δ d L U marked := by
    have := (E.midSpent_le M marked).trans ((a.spent.trans e.spent).spending marked)
    unfold finalCap
    omega
  obtain ⟨D,g,par⟩ := q.saved.place (e.old.trans a.old) e.sound m narrow (q.saved_free a e) fit many
  have t := e.trans g
  obtain ⟨left,full⟩ := q.left a t
  exact ⟨D,t.sound,t.old.trans a.old,left,full,
    fun _ hi lo => t.old.paid (a.exact.long _ hi lo),par,
    ((a.spent.trans t.spent).spending marked).trans (by unfold finalCap; omega)⟩

#print axioms Plan.middle

end
end Cut.MixClose
