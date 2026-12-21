import Cut.MixCopiesScales

/-! Fix the parity degree bound before the accuracy, opening and
contact parameters. A rare even vertex cannot lie in the interior
of a supplied copy, by their common shape. -/
namespace Cut.MixCopies
open G57 MixSupply Slice MixOpen MixClose MixInput Finset Filter
open scoped Classical
noncomputable section

variable {T : Family} {B C E : Sets T} {k d L : ℕ} {p : Fin k × (Fin k → Fin k)}

theorem protected_sites (a : Mixed T) (h : Hubs T B)
    (many : Linear (orders T) (counts C))
    (ok : ∀ i, ∀ x ∈ C i, x ∈ (T i).copies (B i) ∧ (T i).shape x p)
    (pool : ParityPool T E d) (even : ∀ i, E i = ∅ ∨ E i = evens (T i)) (l : 0 < L)
    (t : ℕ) :
    ∃ K : ℕ, k < K ∧ ∀ᶠ i in U, ∃ H q,
      LeafSites (T i) (B i) ((C i).image (T i).R.parent)
        (reserve (T i) (C i)) L K t H q ∧ Parity (T i) H d := by
  let G (i : ℕ) := (C i).image (T i).R.parent
  have yes : ∀ᶠ i in U, G i ⊆ B i ∧ (G i).Nonempty := by
    refine (many.grows a.grows 1).mono ?_
    intro i pos
    refine ⟨image_subset_iff.mpr ?_,(card_pos.mp pos).image _⟩
    intro x hx
    exact ((T i).mem_roots.mp ((T i).mem_copies.mp (ok i x hx).1).1).2.2
  have free : ∀ᶠ i in U, E i ⊆ reserve (T i) (C i) := by
    obtain ⟨c,large⟩ := many
    refine (large.and (pool.1 c)).mono ?_
    rintro i ⟨x,y⟩
    have low : (E i).card < (C i).card := by
      by_contra! e
      exact y.not_ge (x.trans (Nat.mul_le_mul_left c e))
    rcases even i with e|e
    · rw [e]
      exact empty_subset _
    rw [e] at low ⊢
    exact even_off (h.root i) (fun _ hx => (ok i _ hx).1)
      (fun _ hx => (ok i _ hx).2) low
  have allow : ∀ K, k < K → ∀ᶠ i in U, Protected (T i) (B i) (reserve (T i) (C i)) K := by
    intro K big
    apply Eventually.of_forall
    intro i
    apply copies_protected (h.root i) (fun _ hx => (ok i _ hx).1)
    intro x hx
    obtain ⟨e,b⟩ := (ok i x hx).2
    rw [Render.size (e := e) (p := p) b]
    exact big
  obtain ⟨K,big,got⟩ := leaf_cutoff a h l yes free pool.1 allow t
  refine ⟨K,big,(got.and pool.2.2).mono ?_⟩
  rintro i ⟨⟨H,q,v,e⟩,use⟩
  exact ⟨H,q,v,use H e⟩

#print axioms protected_sites
end
end Cut.MixCopies
