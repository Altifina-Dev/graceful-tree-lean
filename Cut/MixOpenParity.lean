import Cut.MixOpenLeafSites

/-!
Choose the parity alternative before fixing the site accuracy.
In one case every even degree is at a site. In the other there
is a positive density of bounded even degrees.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset Filter
open scoped Classical

noncomputable def toggle (T : Tree) (D : ℕ) := evens T \ T.high D

def Parity (T : Tree) (H : Finset T.V) (D : ℕ) :=
  evens T ⊆ H ∨ T.size ≤ D*(toggle T D).card

theorem bounded_evens (T : Tree) {c : ℕ} (a : T.size ≤ c*(evens T).card) :
    T.size ≤ 4*c*(toggle T (4*c)).card := by
  have cmp : (evens T).card ≤ (T.high (4*c)).card + (toggle T (4*c)).card := by
    have := le_card_sdiff (T.high (4*c)) (evens T)
    unfold toggle
    omega
  have low := Nat.mul_le_mul_left c cmp
  rw [Nat.mul_add] at low
  have high := T.high_count (4*c)
  rw [Nat.mul_assoc] at high ⊢
  omega

variable {T : Family} {B A F : Sets T} {L k : ℕ}

theorem even_cutoff (a : Mixed T) (h : Hubs T B) (l : 0 < L)
    (supply : ∀ᶠ i in U, A i ⊆ B i ∧ (A i).Nonempty)
    (rare : Tiny (orders T) (fun i => (evens (T i)).card) →
      ∀ᶠ i in U, evens (T i) ⊆ F i)
    (protect : ∀ K, k < K → ∀ᶠ i in U, Protected (T i) (B i) (F i) K) :
    ∃ D : ℕ, ∀ d : ℕ, ∃ K : ℕ, k < K ∧ ∀ᶠ i in U, ∃ H p,
      LeafSites (T i) (B i) (A i) (F i) L K d H p ∧ Parity (T i) H D := by
  rcases tiny_or_linear (orders T) (fun i => (evens (T i)).card) with tiny|⟨c,many⟩
  · refine ⟨1,fun d => ?_⟩
    obtain ⟨K,big,got⟩ := leaf_cutoff (E := fun i => evens (T i))
      a h l supply (rare tiny) tiny protect d
    refine ⟨K,big,got.mono ?_⟩
    rintro i ⟨H,p,v,e⟩
    exact ⟨H,p,v,.inl e⟩
  refine ⟨4*c,fun d => ?_⟩
  have tiny : Tiny (orders T) (counts (T := T) (fun _ => ∅)) := by
    simpa only [counts,card_empty] using a.grows.const 0
  obtain ⟨K,big,got⟩ := leaf_cutoff (E := fun _ => ∅)
    a h l supply (Eventually.of_forall (fun _ => empty_subset _)) tiny protect d
  refine ⟨K,big,(got.and many).mono ?_⟩
  rintro i ⟨⟨H,p,v,_⟩,high⟩
  exact ⟨H,p,v,.inr (bounded_evens _ high)⟩

theorem forest_sites (a : Mixed T) (h : Hubs T B) (l : 0 < L) :
    ∃ D : ℕ, ∀ d : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ᶠ i in U, ∃ H p,
      LeafSites (T i) (B i) {(T i).R.root} univ L K d H p ∧ Parity (T i) H D := by
  apply even_cutoff (A := fun i => {(T i).R.root}) (F := fun _ => univ) (k := 0) a h l
  · exact Eventually.of_forall fun i =>
      ⟨singleton_subset_iff.mpr (h.root i),singleton_nonempty _⟩
  · exact fun _ => Eventually.of_forall fun _ => subset_univ _
  exact fun _ _ => Eventually.of_forall fun _ => unprotected _ _ _

theorem copy_sites {C : Sets T} {r : Fin k × (Fin k → Fin k)}
    (a : Mixed T) (h : Hubs T B) (l : 0 < L)
    (many : Linear (orders T) (counts C))
    (ok : ∀ i, ∀ x ∈ C i, x ∈ (T i).copies (B i) ∧ (T i).shape x r) :
    ∃ D : ℕ, ∀ d : ℕ, ∃ K : ℕ, k < K ∧ ∀ᶠ i in U, ∃ H p,
      LeafSites (T i) (B i) ((C i).image (T i).R.parent)
        (reserve (T i) (C i)) L K d H p ∧ Parity (T i) H D := by
  apply even_cutoff (A := fun i => (C i).image (T i).R.parent)
    (F := fun i => reserve (T i) (C i)) a h l
  · refine (many.grows a.grows 1).mono ?_
    intro i pos
    refine ⟨image_subset_iff.mpr ?_,(card_pos.mp pos).image _⟩
    intro x hx
    exact ((T i).mem_roots.mp ((T i).mem_copies.mp (ok i x hx).1).1).2.2
  · intro tiny
    obtain ⟨c,large⟩ := many
    refine (large.and (tiny c)).mono ?_
    rintro i ⟨u,v⟩
    apply even_off (h.root i) (fun _ hx => (ok i _ hx).1) (fun _ hx => (ok i _ hx).2)
    by_contra! e
    exact v.not_ge (u.trans (Nat.mul_le_mul_left c e))
  intro K big
  apply Eventually.of_forall
  intro i
  apply copies_protected (h.root i) (fun _ hx => (ok i _ hx).1)
  intro x hx
  obtain ⟨e,b⟩ := (ok i x hx).2
  rw [Render.size (e := e) (p := r) b]
  exact big

#print axioms copy_sites
#print axioms forest_sites

end Cut.MixOpen
