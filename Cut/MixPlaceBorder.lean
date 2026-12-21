import Cut.MixPlaceSelect

/-!
Ban a set of components and the ordinary labels along the left
border of each block. A listed contact remaining outside a pair
must then be a held vertex.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}
namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def allow (P : Plan V J C W path) (M B t : ℕ) (ban : Finset C)
    (i : C) (z : Result V W) :=
  i ∉ ban ∧ ∀ x ∈ P.block i, ¬ P.U.Held z.pending x → z.label x ∉ border M B t

variable {ban : Finset C} {t : ℕ} {R : ℤ → Finset V}

theorem exceptions (keep : s.keep = allow P M B t ban)
    (bound : ∀ v, 0 ≤ s.site v ∧ s.site v ≤ t)
    (light : ∀ x a, Edge.contact x a ∈ P.s → P.L.comp x ∉ ban →
      (∀ v, a ≠ s.site v) → x ∈ R a)
    (held : ∀ z x v, Edge.contact x (s.site v) ∈ P.s → P.U.Held z.pending x →
      billed P s.zero z (.contact x (s.site v)) → x ∈ R (s.site v)) :
    s.Exceptions R := by
  intro i z m stay x a g fee left
  rw [keep] at stay
  obtain ⟨arc,owner⟩ := P.mem_arcs.mp g
  change P.L.comp x = i at owner
  by_cases listed : ∃ v, a = s.site v
  · obtain ⟨v,rfl⟩ := listed
    by_cases h : P.U.Held z.pending x
    · exact held z x v arc h fee
    have mem := P.mem_block.mpr owner
    have legal := P.row_legal m
    have pos : 0 < z.label x - s.site v := (legal.length _ arc fee.1).1
    have top := (mem_ranks.mp (legal.vertex _ (P.U.not_held_live h)).1).2
    have range := s.range
    let q : Group M B s.site := ⟨(v,z.label x),same_pair s.positive (bound v).1
      (bound v).2 (by omega) (by omega) (stay.2 x mem h)⟩
    have pair : q ∈ (order P s.site M B s.zero i z).pairs :=
      (mem_buy P s.site).mpr ⟨x,mem,arc,h,rfl⟩
    exact False.elim ((mem_sdiff.mp left).2 (mem_biUnion.mpr
      ⟨q,pair,mem_insert_of_mem (mem_singleton.mpr rfl)⟩))
  exact light x a arc (owner ▸ stay.1) (not_exists.mp listed)

omit [Fintype S] in
theorem loss_label (a : s.Affordable) (j : ℤ) :
    ∑ i, P.weight i (fun z => ∃ x ∈ P.block i, P.labelEvent x j z) ≤ 2 := by
  have pos : 0 ≤ Windows.labelLoss P.D j := by
    refine sum_nonneg fun i _ => Reserve.rows_nonneg P.K.valid (fun _ => ?_)
    unfold MixWeight.hit
    split <;> norm_num
  apply le_trans _ (le_trans (P.row_labels j) (by linarith only [pos,a.vertices,s.pos]))
  refine P.global_cover univ P.L.comp _ (fun x => P.labelEvent x j) ?_
  rintro i z _ ⟨x,m,b⟩
  exact ⟨x,mem_univ _,P.mem_block.mp m,b⟩

#print axioms exceptions
#print axioms loss_label

end Setting
end
end Cut.MixPlace
