import Cut.CompressSegment

/-!
The ancestor closure of the sites has no other leaves. Suppress
all unary vertices except sites and the chosen initial two edges.
-/

namespace Cut.Compress

open G57 List Finset

variable {V : Type*} {R : Rooting V} {A S : Finset V} {χ : V → Bool}

structure Spine (R : Rooting V) (S A : Finset V) : Prop where
  sites : S ⊆ A
  root : R.root ∈ S
  parent : ∀ x ∈ A, R.parent x ∈ A
  child : ∀ x ∈ A, x ∉ S → ∃ y ∈ A, R.parent y = x

theorem spine [Fintype V] (R : Rooting V) (root : R.root ∈ S) :
    ∃ A, Spine R S A := by
  classical
  let A := univ.filter (fun x => ∃ v ∈ S, ∃ n : ℕ, R.parent^[n] v = x)
  have mem {x} : x ∈ A ↔ ∃ v ∈ S, ∃ n : ℕ, R.parent^[n] v = x := by simp [A]
  refine ⟨A,fun _ hx => mem.mpr ⟨_,hx,0,rfl⟩,root,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,n,rfl⟩ := mem.mp hx
    exact mem.mpr ⟨v,hv,n+1,Function.iterate_succ_apply' ..⟩
  · intro x hx out
    obtain ⟨v,hv,n,rfl⟩ := mem.mp hx
    cases n with
    | zero => exact (out hv).elim
    | succ n =>
      exact ⟨_,mem.mpr ⟨v,hv,n,rfl⟩,(Function.iterate_succ_apply' ..).symm⟩

namespace Spine

theorem initial (h : Spine R S A) (proper : Proper R χ)
    (other : ∃ v ∈ S, v ≠ R.root ∧ χ v = χ R.root) :
    ∃ w ∈ A, ∃ x ∈ A, w ≠ R.root ∧ R.parent w = R.root ∧ R.parent x = w := by
  obtain ⟨v,hv,ne,e⟩ := other
  have above : R.parent v ≠ R.root := by
    intro he
    have := proper v ne
    rw [he,e] at this
    cases t : χ R.root <;> simp [t] at this
  have ha := h.sites hv
  clear hv e
  induction v using WellFounded.induction (measure R.depth).wf with
  | h v ih =>
    have hp := h.parent _ ha
    by_cases eq : R.parent (R.parent v) = R.root
    · exact ⟨_,hp,v,ha,above,eq,rfl⟩
    · exact ih _ (R.fall _ ne) above eq hp

def rooting (h : Spine R S A) : Rooting ↥A where
  root := ⟨R.root,h.sites h.root⟩
  parent x := ⟨R.parent x.val,h.parent _ x.property⟩
  depth x := R.depth x.val
  fixed := Subtype.ext R.fixed
  fall x hx := R.fall x.val (fun he => hx (Subtype.ext he))

variable [DecidableEq V]

noncomputable def childrenAt (R : Rooting V) (A : Finset V) (x : V) :=
  A.filter (fun y => R.parent y = x)

noncomputable def forks (R : Rooting V) (A : Finset V) :=
  A.filter (fun x => 2 ≤ (childrenAt R A x).card)

theorem fork_count (h : Spine R S A) : (forks R A).card ≤ S.card := by
  have total : ∑ x ∈ A, (childrenAt R A x).card = A.card := by
    exact (Finset.card_eq_sum_card_fiberwise (s := A) (t := A)
      (f := R.parent) (fun _ hx => h.parent _ hx)).symm
  have pos (x : V) (hx : x ∈ A) :
      1 + (if 2 ≤ (childrenAt R A x).card then 1 else 0) ≤
        (childrenAt R A x).card + (if x ∈ S then 1 else 0) := by
    by_cases hm : x ∈ S
    · split_ifs <;> omega
    obtain ⟨y,hy,eq⟩ := h.child x hx hm
    have := Finset.card_pos.mpr (show (childrenAt R A x).Nonempty from
      ⟨y,mem_filter.mpr ⟨hy,eq⟩⟩)
    split_ifs <;> omega
  have cmp := Finset.sum_le_sum pos
  rw [sum_add_distrib,sum_add_distrib,total,← Finset.card_filter,← Finset.card_filter] at cmp
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cmp
  exact (Nat.le_of_add_le_add_left cmp).trans
    ((Finset.card_le_card (show A.filter (· ∈ S) ⊆ S from fun _ hm => (mem_filter.mp hm).2)))

noncomputable def cut (h : Spine R S A) (B : Finset V) (incl : S ⊆ B) :
    Suppression h.rooting where
  keep x := x.val ∈ B ∪ forks R A
  base := mem_union_left _ (incl h.root)
  child x outside := by
    obtain ⟨y,hy,eq⟩ := h.child x.val x.property
      (fun hx => outside (mem_union_left _ (incl hx)))
    have one : (childrenAt R A x.val).card ≤ 1 := by
      by_contra hn
      exact outside (mem_union_right _ (mem_filter.mpr ⟨x.property,by omega⟩))
    refine ⟨⟨y,hy⟩,Subtype.ext eq,?_⟩
    intro z hz
    exact Subtype.ext (Finset.card_le_one.mp one z.val
      (mem_filter.mpr ⟨z.property,congrArg Subtype.val hz⟩)
        y (mem_filter.mpr ⟨hy,eq⟩))

theorem size (h : Spine R S A) (B : Finset V) (incl : S ⊆ B)
    [Fintype (h.cut B incl).Kept] :
    Fintype.card (h.cut B incl).Kept ≤ B.card + S.card := by
  let f : (h.cut B incl).Kept → ↥(B ∪ forks R A) := fun x => ⟨x.val.val,x.property⟩
  have bound := Fintype.card_le_of_injective f (fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(B ∪ forks R A) => z.val) he)))
  rw [Fintype.card_coe] at bound
  exact bound.trans ((card_union_le ..).trans (Nat.add_le_add_left h.fork_count _))

#print axioms size

end Spine
end Cut.Compress
