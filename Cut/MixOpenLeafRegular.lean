import Cut.MixOpenMiss

/-!
Choose the optional parity component and form the remaining
regular forest. The extra cost from a held component is bounded
by the square of the fixed component cutoff.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open scoped Classical
noncomputable section

variable {T : Tree} {H P J U C F Y : Finset T.V} {p q : T.V → ℤ}
    {X S M L Z K Δ d b a : ℕ} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}

theorem forest_regular (h : LeafSites T U C F L K b H p) (e : 2 ∣ L)
    (w : Frame T H P q X S M) (old : Set.EqOn q p H)
    (menu : Menu T P q M S L A z)
    (shift : 2 ∣ X) (parity : Parity T H d) (small : d*(P.card+J.card) < T.size)
    (g : Guard T H P J S A) (few : J.card ≤ a) (closed : Closed T.R J)
    (near : ∀ x ∈ J, T.Clear H Δ 2 x) (place : P ⊆ H ∪ J) :
    ∃ m f V, Regular (⟨P,q⟩ : Board T) H m f false K ∧
      Later (⟨P,q⟩ : Board T) false X S Δ d A m (J \ P) V ∧
      Loss T P m (a+K) (a*Δ + K*K) := by
  obtain ⟨V,hV,dis,save⟩ := pivot h.toSites e w old shift parity small
  obtain ⟨f,split⟩ := h.components
  obtain ⟨reg,later⟩ := leaf_part w.old h.closed split place g menu
    (forest_layer h.closed w.old place closed near g) dis save
  exact ⟨_,f,V,reg,later,leaf_loss w.old split h.degrees hV few
    (fun x hx => (near x hx).here.2)⟩

theorem copy_regular (h : LeafSites T U (C.image T.R.parent) (reserve T C) L K b H p)
    (e : 2 ∣ L) (w : Frame T H P q 0 S M) (old : Set.EqOn q p H)
    (menu : Menu T P q M S L A z) (parity : Parity T H d)
    (root : T.R.root ∈ U) (good : C ⊆ T.copies U)
    (k : ℕ) (size : ∀ x ∈ C, (T.subtree x).card ≤ k)
    (small : d*(P.card+S*k) < T.size) (sub : Y ⊆ C) (r : Chosen T H P Y S A) :
    ∃ m f V, Regular (⟨P,q⟩ : Board T) H m f false K ∧
      Later (⟨P,q⟩ : Board T) false 0 S 0 d A m ∅ V ∧
      Loss T P m (S*k+K) (S*k*(k+1) + K*K) ∧ P.card ≤ H.card + S*k := by
  let J := Y.biUnion T.subtree
  have few : J.card ≤ S*k := by
    rw [← r.size]
    exact card_biUnion_le_card_mul _ _ _ (fun x hx => size x (sub hx))
  obtain ⟨V,hV,dis,save⟩ := pivot h.toSites e w old (dvd_zero _) parity
    ((Nat.mul_le_mul_left d (Nat.add_le_add_left few _)).trans_lt small)
  obtain ⟨f,split⟩ := h.components
  obtain ⟨place,g,layer⟩ := copy_layer (Δ := 0) root (sub.trans good) h.hubs h.closed w.old r
  obtain ⟨reg,later⟩ := leaf_part w.old h.closed split place g menu layer dis save
  have protect := copies_protected (K := k+1) root (sub.trans good)
    (fun x hx => Nat.lt_succ_of_le (size x (sub hx)))
  have deg (x) (hx : x ∈ J) := protect.small x (fun p => mem_compl.mp p hx)
  exact ⟨_,f,V,reg,later,leaf_loss w.old split h.degrees hV few deg,
    (card_le_card place).trans ((card_union_le _ _).trans (Nat.add_le_add_left few _))⟩

#print axioms forest_regular
#print axioms copy_regular

end
end Cut.MixOpen
