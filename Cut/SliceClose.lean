import Cut.SliceSeeds

/-!
Expose the closure as a sequence of single insertions with bounded
numbers of earlier neighbors. An application can extend its own
placement invariant along this sequence.
-/

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V C : Type*}

inductive Steps (R : Rooting V) (b : ℕ) (F : Finset V) : Finset V → Prop
  | start : Steps R b F F
  | next {J : Finset V} {x : V} (path : Steps R b F J) (fresh : x ∉ J)
      (lo : 2 ≤ (near R J x).card) (hi : (near R J x).card ≤ b + 1) :
      Steps R b F (insert x J)

variable {R : Rooting V} {H F J : Finset V} {b k : ℕ}

theorem Steps.sub (p : Steps R b F J) : F ⊆ J := by
  induction p with
  | start => exact Subset.rfl
  | next _ _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem Steps.budget (p : Steps R b F J) (h : Budget R F k) : Budget R J k := by
  induction p with
  | start => exact h
  | next _ no lo _ ih => exact ih.force no lo

variable [Fintype V]

theorem close {tag : V → C} (old : Closed R H) (part : Partitioned R H tag)
    (sub : H ⊆ F) (s : Seeds R H F tag b) : ∃ J, Steps R b F J ∧ Closed R J := by
  let ok (J : Finset V) := Steps R b F J ∧ Seeds R H J tag b
  let sets := univ.filter ok
  have some : sets.Nonempty := ⟨F,mem_filter.mpr ⟨mem_univ _,.start,s⟩⟩
  obtain ⟨J,hJ,maximal⟩ := exists_max_image sets Finset.card some
  obtain ⟨p,h⟩ := (mem_filter.mp hJ).2
  refine ⟨J,p,?_⟩
  intro x hx
  by_contra! e
  obtain ⟨a,t⟩ := h.step old (sub.trans p.sub) part hx e
  have bound := maximal (insert x J) (mem_filter.mpr ⟨mem_univ _,p.next hx e a,t⟩)
  rw [card_insert_of_notMem hx] at bound
  omega

theorem close_batch (old : Closed R H) (sub : H ⊆ F) (size : F.card ≤ H.card + b) :
    ∃ J, Steps R b F J ∧ Closed R J := by
  apply close (tag := fun _ => ()) old (fun _ _ _ _ _ => rfl) sub
  intro c
  have h : piece H F (fun _ => ()) c ⊆ F \ H :=
    fun _ e => mem_sdiff.mpr ⟨(mem_piece.mp e).1,(mem_piece.mp e).2.1⟩
  have v := card_le_card h
  rw [card_sdiff_of_subset sub] at v
  omega

theorem close_slots {tag : V → C} (old : Closed R H) (part : Partitioned R H tag)
    (sub : H ⊆ F) (one : Set.InjOn tag ((F \ H : Finset V) : Set V)) :
    ∃ J, Steps R 1 F J ∧ Closed R J := by
  apply close old part sub
  intro c
  apply le_trans _ (Nat.le_add_left _ _)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a,b,e⟩ := mem_piece.mp hx
  obtain ⟨d,f,g⟩ := mem_piece.mp hy
  exact one (mem_sdiff.mpr ⟨a,b⟩) (mem_sdiff.mpr ⟨d,f⟩) (e.trans g.symm)

end Cut.Slice
