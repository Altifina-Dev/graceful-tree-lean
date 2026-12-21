import Cut.DictBuild

/-!
Bound the full incidence of the selected rows, including the prescribed
positions. Any small compatible list of requests can then be granted
simultaneously. Keep every outstanding target occupied while extending
the requests one at a time.
-/

namespace Cut.Dict
open Finset

variable {A S R : Type*} [DecidableEq R] {P : Data A S R} {L b B K : ℕ} {D : A → Finset S}

def Compatible (I : Finset A) (C : A → Finset R) : Prop :=
  ∀ a ∈ I, ∀ i ∈ I, a ≠ i → Disjoint (C a) (C i)

namespace Library

variable (h : Library P L b B D)

include h

theorem incidence (targets : ∀ x, load P.tags P.target x ≤ K) (x : R) :
    degree P.tags D P.row x ≤ B+K*L := by
  calc
    _ ≤ ∑ i ∈ P.tags, (load (D i) (P.extra i) x +
        (if x ∈ P.target i then L else 0)) := by
      refine sum_le_sum (fun i hi => ?_)
      by_cases hx : x ∈ P.target i
      · rw [if_pos hx]
        exact ((load_le _ _ _).trans (h.size i hi).le).trans (Nat.le_add_left _ _)
      · simp only [load,Data.extra,mem_sdiff,hx,not_false_eq_true,and_true,if_false,add_zero]
        exact le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const]
      refine Nat.add_le_add (h.cap x) ?_
      simpa [load] using Nat.mul_le_mul_right L (targets x)

variable [DecidableEq A] [DecidableEq S] {Q : Finset A}

/-- Extend one target to a complete row, avoiding all the other
footprints. Every resource outside its target rules out at most one
of the L choices. -/
theorem extend (sub : Q ⊆ P.tags) (room : (Q.card-1)*b < L) {C : A → Finset R}
    (width : ∀ i ∈ Q, (C i).card ≤ b) (ok : Compatible Q C)
    (a : A) (ha : a ∈ Q) (eq : C a = P.target a) :
    ∃ t ∈ D a, ∀ j ∈ Q, a ≠ j → Disjoint (P.row a t) (C j) := by
  let T := (Q.erase a).biUnion C
  have bound : T.card ≤ (Q.card-1)*b := by
    rw [← card_erase_of_mem ha]
    exact card_biUnion_le_card_mul _ _ b (fun j hj => width j (mem_erase.mp hj).2)
  obtain ⟨t,ht,_,avoidT⟩ := avoid (h.one a (sub ha)) T ∅ (by
    rw [mul_one,card_empty,add_zero,h.size a (sub ha)]
    exact bound.trans_lt room)
  refine ⟨t,ht,?_⟩
  intro j hj ne
  refine disjoint_left.mpr ?_
  intro x hx hit
  by_cases hp : x ∈ P.target a
  · rw [← eq] at hp
    exact disjoint_left.mp (ok a ha j hj ne) hp hit
  · exact disjoint_left.mp avoidT (mem_sdiff.mpr ⟨hx,hp⟩)
      (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,hit⟩)

private theorem partial_rows (sub : Q ⊆ P.tags) (room : (Q.card-1)*b < L)
    (ok : Compatible Q P.target) (I : Finset A) (hs : I ⊆ Q) :
    ∃ C : A → Finset R, Compatible Q C ∧ (∀ i ∈ Q, (C i).card ≤ b) ∧
      (∀ i ∈ I, ∃ t ∈ D i, C i = P.row i t) ∧ ∀ i ∉ I, C i = P.target i := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨P.target,ok,?_,by simp,by simp⟩
    intro i hi
    have hm : 0 < (D i).card := by rw [h.size i (sub hi)]; omega
    obtain ⟨t,ht⟩ := card_pos.mp hm
    exact (card_le_card (h.covers i (sub hi) t ht)).trans (h.width i (sub hi) t ht)
  | @insert a I hn ih =>
    obtain ⟨ha,si⟩ := insert_subset_iff.mp hs
    obtain ⟨C,pair,width,done,other⟩ := ih si
    obtain ⟨t,ht,clear⟩ := h.extend sub room width pair a ha (other a hn)
    refine ⟨Function.update C a (P.row a t),?_,?_,?_,?_⟩
    · intro i hi j hj ne
      by_cases he : i = a
      · subst i
        rw [Function.update_self,Function.update_of_ne ne.symm]
        exact clear j hj ne
      rw [Function.update_of_ne he]
      by_cases he' : j = a
      · subst j
        rw [Function.update_self]
        exact (clear i hi ne.symm).symm
      rw [Function.update_of_ne he']
      exact pair i hi j hj ne
    · intro i hi
      by_cases he : i = a
      · subst i
        rw [Function.update_self]
        exact h.width a (sub ha) t ht
      rw [Function.update_of_ne he]
      exact width i hi
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨t,ht,Function.update_self ..⟩
      rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction)]
      exact done i hi
    · intro i hi
      obtain ⟨ne,hn'⟩ := not_or.mp (mt mem_insert.mpr hi)
      rw [Function.update_of_ne ne]
      exact other i hn'

theorem simultaneous (sub : Q ⊆ P.tags) (room : (Q.card-1)*b < L)
    (ok : Compatible Q P.target) :
    ∃ f : Q → S, (∀ a : Q, f a ∈ D a) ∧
      ∀ a j : Q, a ≠ j → Disjoint (P.row a (f a)) (P.row j (f j)) := by
  obtain ⟨C,pair,_,done,_⟩ := h.partial_rows sub room ok Q (Subset.rfl)
  have pick (i : Q) : ∃ t ∈ D i, C i = P.row i t := done i i.property
  choose f hf he using pick
  refine ⟨f,hf,?_⟩
  intro a j ne
  rw [← he a,← he j]
  exact pair a a.property j j.property (fun e => ne (Subtype.ext e))

/-- The window application needs at most six simultaneous requests.
Each row has at most seven physical resources, counting the two ends of
a path anchor separately. Fifty alternatives also suffice for intervals. -/
theorem six (sub : Q ⊆ P.tags) (small : Q.card ≤ 6) (ok : Compatible Q P.target)
    (width : b ≤ 7) (many : 50 ≤ L) :
    ∃ f : Q → S, (∀ a : Q, f a ∈ D a) ∧
      ∀ a j : Q, a ≠ j → Disjoint (P.row a (f a)) (P.row j (f j)) :=
  h.simultaneous sub (by
    have := Nat.mul_le_mul (show Q.card-1 ≤ 5 by omega) width
    omega) ok

#print axioms incidence
#print axioms six

end Library
end Cut.Dict
