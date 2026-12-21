import Cut.MixSupplyShade

/-!
Select a maximal separated set. Bounded degrees through the
separation radius give an explicit factor for the loss in size.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

namespace Tree
variable (T : Tree)

def Separated (r : ℕ) (s : Finset T.V) :=
  ∀ x ∈ s, ∀ y ∈ s, T.Reach r x y → x = y

variable {T} {r : ℕ} {s u : Finset T.V}

theorem Separated.sub (p : T.Separated r s) (h : u ⊆ s) : T.Separated r u :=
  fun x hx y hy => p x (h hx) y (h hy)

theorem maximal (T : Tree) (r : ℕ) (s : Finset T.V) :
    ∃ u ⊆ s, T.Separated r u ∧ s ⊆ u.biUnion (T.ball r) := by
  let allowed (u : Finset T.V) := T.Separated r u
  let choices := s.powerset.filter allowed
  have some : choices.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨u,hu,top⟩ := exists_max_image choices Finset.card some
  obtain ⟨a,ok⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp a
  refine ⟨u,sub,ok,?_⟩
  intro x hx
  by_contra miss
  have far (y) (hy : y ∈ u) (edge : T.Reach r y x) :=
    miss (mem_biUnion.mpr ⟨y,hy,mem_ball.mpr edge⟩)
  have fresh : x ∉ u := fun h => far x h (.self _ _ _)
  have step : allowed (insert x u) := by
    intro y hy z hz near
    rcases mem_insert.mp hy with rfl|b <;> rcases mem_insert.mp hz with rfl|c
    · rfl
    · exact (far _ c near.flip).elim
    · exact (far _ b near).elim
    exact ok _ b _ c near
  have cmp := top _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),step⟩)
  rw [card_insert_of_notMem fresh] at cmp
  omega

theorem pack (T : Tree) {H : Finset T.V} {D r : ℕ} (s : Finset T.V)
    (clear : ∀ x ∈ s, T.Clear H D r x) :
    ∃ u ⊆ s, T.Separated r u ∧ s.card ≤ (D+1)^r*u.card := by
  obtain ⟨u,sub,sep,cover⟩ := T.maximal r s
  refine ⟨u,sub,sep,(card_le_card cover).trans ?_⟩
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ (fun x hx => ball_bound (clear x (sub hx)))

theorem Separated.left (p : T.Separated (r+r) s) (v : Finset T.V) :
    ∃ u ⊆ s, s.card ≤ u.card + v.card ∧
      ∀ x ∈ u, ∀ y ∈ v, ¬ T.Reach r x y := by
  let hit (y : T.V) := s ∩ T.ball r y
  have unique (y : T.V) : (hit y).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨b,e⟩ := mem_inter.mp hx
    obtain ⟨c,f⟩ := mem_inter.mp hz
    exact p _ b _ c ((mem_ball.mp e).flip.append (mem_ball.mp f))
  have few := card_biUnion_le_card_mul v hit 1 (fun y _ => unique y)
  rw [mul_one] at few
  refine ⟨s \ v.biUnion hit,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff (v.biUnion hit) s
    omega
  intro x hx y hy near
  obtain ⟨b,e⟩ := mem_sdiff.mp hx
  exact e (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨b,mem_ball.mpr near.flip⟩⟩)

end Tree

theorem separate {T : Family} {H s : Sets T} {r D : ℕ}
    (linear : Linear (orders T) (fun i => (s i).card))
    (clear : ∀ i, ∀ x ∈ s i, (T i).Clear (H i) D r x) :
    ∃ u : Sets T, Linear (orders T) (fun i => (u i).card) ∧
      ∀ i, u i ⊆ s i ∧ (T i).Separated r (u i) := by
  choose u sub ok cmp using fun i => (T i).pack (s i) (clear i)
  exact ⟨u,linear.of_mul _ (Eventually.of_forall cmp),fun i => ⟨sub i,ok i⟩⟩

#print axioms separate
#print axioms Tree.Separated.left

end Cut.MixSupply
