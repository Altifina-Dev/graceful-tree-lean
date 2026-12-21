import Cut.PickProduct

/-!
Weight and pair-load estimates for the sequential choice of disjoint rows.
A neighborhood describes which objects can share an initial menu.
-/

namespace Cut.Pick

open Finset
open scoped Classical

structure Table (V R : Type*) where
  rows : Finset R
  row : R → Finset V
  near : V → Finset V
  w : R → ℝ
  self : ∀ x, x ∈ near x
  symm : ∀ x y, x ∈ near y → y ∈ near x
  nonneg : ∀ e ∈ rows, 0 ≤ w e
  nonempty : ∀ e ∈ rows, (row e).Nonempty
  separate : ∀ e ∈ rows, ∀ x ∈ row e, ∀ y ∈ row e, y ∈ near x → y = x

namespace Table

variable {V R : Type*} [DecidableEq V] (P : Table V R)

def through (x : V) := P.rows.filter (fun e => x ∈ P.row e)

noncomputable def demand (x : V) := ∑ e ∈ P.through x, P.w e

def apart (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, y ∈ P.near x → y = x

def free (S : Finset V) (x : V) (e : R) :=
  ∀ y ∈ P.row e, y ∈ S.biUnion P.near → y = x

structure Sparse (b d : ℕ) (η : ℝ) : Prop where
  width : ∀ e ∈ P.rows, (P.row e).card ≤ b
  radius : ∀ x, (P.near x).card ≤ d
  load : unit P.demand
  pair : ∀ x y, y ≠ x → ∑ e ∈ (P.through x).filter (fun e => y ∈ P.row e), P.w e ≤ η
  small : 0 ≤ η

variable {P} {b d : ℕ} {η : ℝ} {S : Finset V} {x : V} {e : R}

theorem mem_through : e ∈ P.through x ↔ e ∈ P.rows ∧ x ∈ P.row e :=
  mem_filter

theorem meet (he : e ∈ P.through x) (hx : x ∈ S) (f : P.free S x e) :
    S ∩ P.row e = {x} := by
  ext y
  rw [mem_inter,mem_singleton]
  constructor
  · exact fun h => f _ h.2 (mem_biUnion.mpr ⟨_,h.1,P.self _⟩)
  rintro rfl
  exact ⟨hx,(mem_through.mp he).2⟩

theorem combined (sep : P.apart S) (he : e ∈ P.through x)
    (hx : x ∈ S) (f : P.free S x e) : P.apart (S ∪ P.row e) := by
  have cross (u v : V) (hu : u ∈ S) (hv : v ∈ P.row e) (h : v ∈ P.near u) : v = u := by
    have eq := f v hv (mem_biUnion.mpr ⟨u,hu,h⟩)
    exact sep u hu v (eq.symm ▸ hx) h
  intro u hu v hv h
  rcases mem_union.mp hu with su|eu <;> rcases mem_union.mp hv with sv|ev
  · exact sep _ su _ sv h
  · exact cross _ _ su ev h
  · exact (cross _ _ sv eu (P.symm _ _ h)).symm
  exact P.separate e (mem_through.mp he).1 _ eu _ ev h

theorem Sparse.exceptional (t : P.Sparse b d η) (S : Finset V) (x : V) :
    ∑ e ∈ (P.through x).filter (fun e => ¬ P.free S x e), P.w e ≤ S.card*d*η := by
  let U := (S.biUnion P.near).erase x
  have bound : U.card ≤ S.card*d := (card_le_card (erase_subset _ _)).trans
    (card_biUnion_le_card_mul S P.near d (fun i _ => t.radius i))
  rw [sum_filter]
  calc
    _ ≤ ∑ e ∈ P.through x, ∑ y ∈ U, if y ∈ P.row e then P.w e else 0 := by
      apply sum_le_sum
      intro e he
      have pos := P.nonneg _ (mem_through.mp he).1
      have ge (y : V) (_ : y ∈ U) : 0 ≤ if y ∈ P.row e then P.w e else 0 := by
        split <;> linarith
      split
      · next h =>
          unfold free at h
          push Not at h
          obtain ⟨y,hy,hU,ne⟩ := h
          have mem : y ∈ U := mem_erase.mpr ⟨ne,hU⟩
          exact (if_pos hy : (if y ∈ P.row e then P.w e else 0) = _).symm.le.trans
            (single_le_sum ge mem)
      · exact sum_nonneg ge
    _ ≤ ∑ _y ∈ U, η := by
      rw [sum_comm]
      apply sum_le_sum
      intro y hy
      rw [← sum_filter]
      exact t.pair _ _ (mem_erase.mp hy).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) t.small

end Table
end Cut.Pick
