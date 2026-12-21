import Cut.MixOpenGapTrials

/-!
Insert the missing deficits in increasing order. One previously
used index removes at most one trial, as does each previously
used left depth. The remaining exclusions are the site grid.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

variable {L X S D h : ℕ} {u : ℕ → ℕ}

theorem filtered {V W : Type*} (B : Finset V) (E : Finset W) (f : V → W)
    (inj : Set.InjOn f B) [DecidablePred (fun v => f v ∈ E)] :
    (B.filter (fun v => f v ∈ E)).card ≤ E.card := by
  apply card_le_card_of_injOn f
  · intro _ m
    exact (mem_filter.mp m).2
  exact fun _ a _ b => inj (mem_filter.mp a).1 (mem_filter.mp b).1

theorem Scale.choose (s : Scale L X S D u) (g : h ∈ gaps X S u)
    {A B : Finset ℕ} (a : A.card ≤ (gaps X S u ∩ range h).card)
    (b : B.card ≤ (gaps X S u ∩ range h).card) :
    ∃ i, Choice L X S h i ∧ i ∉ A ∧ left L h i ∉ B := by
  let V := pool L h
  let P := V.filter (fun n => spare L h n ∈ A)
  let Q := V.filter (fun n => left L h (spare L h n) ∈ B)
  let Z := V.filter (fun n => L^3 ∣ left L h (spare L h n)-X)
  have p : P.card ≤ A.card := filtered _ _ _ (spare_inj L h).injOn
  have q : Q.card ≤ B.card := filtered _ _ _ (s.trials g)
  have z : Z.card ≤ h/L^3 + 1 := s.grid_hits g
  have large : 2*(gaps X S u ∩ range h).card + (h/L^3 + 1) < V.card := s.pool_size g
  have ok : ¬ V ⊆ P ∪ Q ∪ Z := by
    intro sub
    have := card_union_le P Q
    have := card_union_le (P ∪ Q) Z
    have := card_le_card sub
    omega
  obtain ⟨n,m,no⟩ := not_subset.mp ok
  have np : n ∉ P := fun e => no (mem_union_left _ (mem_union_left _ e))
  have nq : n ∉ Q := fun e => no (mem_union_left _ (mem_union_right _ e))
  have nz : n ∉ Z := fun e => no (mem_union_right _ e)
  obtain ⟨i,low⟩ := s.pair g m
  refine ⟨spare L h n,⟨i,(spare_shape _ _ _).2.2,low,?_,?_,
    fun e => nz (mem_filter.mpr ⟨m,e⟩)⟩,
    fun e => np (mem_filter.mpr ⟨m,e⟩),fun e => nq (mem_filter.mpr ⟨m,e⟩)⟩
  · have := (s.gap g).2.1
    have := s.slow
    have := s.big
    have := s.start
    unfold left
    omega
  have := spare_parity s.even h n
  unfold left
  omega

structure Choices (L X S : ℕ) (E : Finset ℕ) (f : ℕ → ℕ) : Prop where
  good : ∀ h ∈ E, Choice L X S h (f h)
  used : Set.InjOn f E
  labels : Set.InjOn (fun h => left L h (f h)) E

theorem fresh_inj {E : Finset ℕ} {f r : ℕ → ℕ} (a : Set.InjOn f E)
    (fix : Set.EqOn r f E) (no : r h ∉ E.image f) : Set.InjOn r (insert h E : Finset ℕ) := by
  intro i hi j hj e
  rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|v
  · rfl
  · exact (no (mem_image.mpr ⟨_,v,(fix v).symm.trans e.symm⟩)).elim
  · exact (no (mem_image.mpr ⟨_,u,(fix u).symm.trans e⟩)).elim
  exact a u v ((fix u).symm.trans (e.trans (fix v)))

theorem Scale.fill (s : Scale L X S D u) :
    ∃ f, Choices L X S (gaps X S u) f := by
  let E := gaps X S u
  have build (h : ℕ) : ∃ f, Choices L X S (E ∩ range h) f := by
    induction h with
    | zero =>
      rw [range_zero,inter_empty]
      exact ⟨id,fun _ e => (notMem_empty _ e).elim,Function.injective_id.injOn,
        fun _ m => (notMem_empty _ m).elim⟩
    | succ h ih =>
      by_cases yes : h ∈ E
      · obtain ⟨f,w⟩ := ih
        let A := E ∩ range h
        obtain ⟨i,c,no,n⟩ := s.choose yes (A := A.image f)
          (B := A.image (fun z => left L z (f z))) card_image_le card_image_le
        let r := Function.update f h i
        have at_h : r h = i := Function.update_self _ _ _
        have fix : Set.EqOn r f A := by
          intro z hz
          exact Function.update_of_ne (mem_range.mp (mem_inter.mp hz).2).ne _ _
        have split : E ∩ range (h+1) = insert h A := by
          ext x
          simp only [A,mem_inter,mem_range,mem_insert]
          by_cases eq : x = h
          · simp [eq,yes]
          have : x < h+1 ↔ x < h := by omega
          simp [eq,this]
        rw [split]
        refine ⟨r,?_,fresh_inj w.used fix (by rw [at_h]; exact no),
          fresh_inj w.labels ?_ (by rw [at_h]; exact n)⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl|a
          · rw [at_h]
            exact c
          rw [fix a]
          exact w.good _ a
        intro z hz
        exact congrArg (left L z) (fix hz)
      have same : E ∩ range (h+1) = E ∩ range h := by
        ext x
        rw [mem_inter,mem_inter,mem_range,mem_range]
        by_cases eq : x = h
        · simp [eq,yes]
        rw [show x < h+1 ↔ x < h by omega]
      rw [same]
      exact ih
  have sub : E ⊆ range S := fun _ e => mem_range.mpr (s.gap e).1
  simpa only [inter_eq_left.mpr sub] using build S

#print axioms Scale.fill

end Cut.MixOpen
