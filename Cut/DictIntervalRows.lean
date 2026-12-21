import Cut.DictInterval

/-!
The centered interval dictionary. If K is a fixed small fraction
of M, the size and participation bounds below are absolute. Both
companions of every terminal are eligible designations, including
when the terminal itself lies close to the actual origin.
-/

namespace Cut.Dict.Triangle
open Finset

variable {M K D : ℕ} {u : ℤ} {v : Tag}

/-- The companion displacements shrink by a factor at most 0.96
until they reach the central region. The bound by 0.52M also leaves
room for the short translations used in the marginal correction. -/
def Closer (M K : ℕ) (v w : Tag) :=
  w ∈ tags M K ∧ 100*|disp M w| ≤ 52*M ∧
    100*|disp M w| ≤ max (100*(K : ℤ)) (96*|disp M v|)

private theorem shrink {w : Tag} (hv : |v.2| ≤ (M : ℤ)) (hk : 2000 ≤ K) (hm : 100*K ≤ M)
    (low : (K : ℤ) ≤ 1000*|w.2|) (eq : 100*|2*disp M w + disp M v| ≤ (K : ℤ)+100) :
    Closer M K v w := by
  have ha := v.1.small M
  have hb := w.1.small M
  unfold Closer
  rw [mem_tags]
  unfold disp at eq ⊢
  simp only [abs_eq_max_neg] at hv ha hb low eq ⊢
  omega

theorem closer (hv : |v.2| ≤ (M : ℤ)) (hk : 2000 ≤ K) (hm : 100*K ≤ M)
    (hu : u ∈ seeds M K v) :
    Closer M K v (first M v u) ∧ Closer M K v (second M v u) := by
  obtain ⟨hb,h₁,h₂⟩ := mem_filter.mp hu
  rw [mem_Icc] at hb
  refine ⟨shrink hv hk hm h₁ ?_,shrink hv hk hm h₂ ?_⟩
  · simp only [first,left,disp,abs_eq_max_neg]
    omega
  · simp only [second,right,disp,abs_eq_max_neg]
    omega

theorem target_bound (M K : ℕ) (x : Tag) : load (tags M K) (system M K).target x ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have hi' : x ∈ ({i} : Finset Tag) := (mem_filter.mp hi).2
  have hj' : x ∈ ({j} : Finset Tag) := (mem_filter.mp hj).2
  exact (mem_singleton.mp hi').symm.trans (mem_singleton.mp hj')

theorem dense (hk : 2000 ≤ K) (hm : 100*K ≤ M) (hd : M ≤ D*K) :
    Dense (system M K) M 9 (200*D) 1 1 3 := by
  have hp : 0 < D := by
    by_contra hn
    rw [show D = 0 by omega, zero_mul] at hd
    omega
  refine ⟨tags_count (by omega) K,target_bound M K,fun v _ u _ => row_width M v u,
    ?_,fun v _ => hit M K v,?_,by omega,by decide⟩
  · intro v _ u _
    exact singleton_subset_iff.mpr (mem_insert_self ..)
  · intro v _
    have := Nat.mul_le_mul_left D (seeds_count M v hk)
    change M*1 ≤ 200*D*(seeds M K v).card
    rw [mul_one,Nat.mul_comm 200 D,Nat.mul_assoc]
    exact hd.trans this

/-- All eligible entries have fifty alternatives. The terms of a row
are in different columns and sum to zero. A fixed entry occurs in at
most 540000D+51 of all the selected rows, counting repetitions. -/
theorem interval_dictionary (hk : 2000 ≤ K) (hm : 100*K ≤ M) (hd : M ≤ D*K)
    (large : 80400*D ≤ M) :
    ∃ dict : Tag → Finset ℤ,
      Library (system M K) 50 3 (bound 9 (200*D) 50 3) dict ∧
      (∀ x, degree (tags M K) dict (row M) x ≤ 540000*D+51) ∧
      (∀ a ∈ tags M K, ∀ t ∈ dict a,
        a.2 + (first M a t).2 + (second M a t).2 = 0 ∧
        Closer M K a (first M a t) ∧ Closer M K a (second M a t)) ∧
      ∀ Q ⊆ tags M K, Q.card ≤ 6 → ∃ f : Q → ℤ, (∀ a : Q, f a ∈ dict a) ∧
        ∀ a j : Q, a ≠ j → Disjoint (row M a (f a)) (row M j (f j)) := by
  have big : 2*(200*D)*(1+50*3+50) ≤ M := by omega
  obtain ⟨dict,lib,cap,_⟩ := dictionary (dense hk hm hd) big
  refine ⟨dict,lib,?_,?_,?_⟩
  · intro x
    have hc := cap x
    change degree (tags M K) dict (row M) x ≤ bound 9 (200*D) 50 3 + 1*50 at hc
    unfold bound at hc
    omega
  · intro a ha t ht
    exact ⟨row_sum M a t,closer (mem_tags.mp ha).1 hk hm (lib.sub a ha ht)⟩
  · intro Q hs hq
    apply lib.six hs hq _ (by decide) le_rfl
    intro a _ i _ ne
    change Disjoint ({a} : Finset Tag) {i}
    simpa using ne.symm

/-- Every seed through an arbitrary terminal has two different
companion tags. A set of damaged positions removes at most its own
size in seeds, even if the terminal is not an eligible designation. -/
theorem losses (M K : ℕ) (v : Tag) (bad : Finset Tag) :
    (seeds M K v).card ≤
      ((seeds M K v).filter (fun u => first M v u ∉ bad ∧ second M v u ∉ bad)).card +
      bad.card := by
  let spoiled := bad.biUnion (fun x =>
    (seeds M K v).filter (fun u => x ∈ (system M K).extra v u))
  have small : spoiled.card ≤ bad.card*1 :=
    card_biUnion_le_card_mul _ _ 1 (fun i _ => hit M K v i)
  rw [mul_one] at small
  have a : ∀ t, first M v t ∈ (system M K).extra v t := by
    intro t
    have ne := v.1.ordered.1
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self ..),fun h =>
      ne (congrArg Prod.fst (mem_singleton.mp h)).symm⟩
  have b : ∀ t, second M v t ∈ (system M K).extra v t := by
    intro t
    have ne := v.1.ordered.2.1
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),fun h =>
      ne (congrArg Prod.fst (mem_singleton.mp h)).symm⟩
  apply le_trans _ (Nat.add_le_add_left small _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro t ht
  by_cases ha : first M v t ∈ bad
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,ha,mem_filter.mpr ⟨ht,a t⟩⟩)
  by_cases hb : second M v t ∈ bad
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hb,mem_filter.mpr ⟨ht,b t⟩⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨ht,ha,hb⟩)

#print axioms interval_dictionary
#print axioms losses

end Cut.Dict.Triangle
