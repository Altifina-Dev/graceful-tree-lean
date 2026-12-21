import Cut.ArmDegrees
import G57.Skeleton

/-! The number of arms equals the actual number of leaves. -/
namespace Cut.Spider
open List SimpleGraph G57

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f m : ℕ}

theorem Model.degrees (tree : Model G f m) (hm : 1 ≤ m) :
    ∃ c, G.degree c = f ∧ ∀ v, v ≠ c → G.degree v ≤ 2 := by
  classical
  obtain ⟨c,as,hf,hb,hv,he⟩ := tree
  have hn := nodup_cons.mp (hv.symm.nodup Finset.univ.nodup_toList)
  have h (v : V) := uses_all v c as
  refine ⟨c,?_,?_⟩
  · have hl := uses_center c as (by
      intro xs hx h0
      have := (hb _ hx).1
      rw [h0,length_nil] at this
      omega)
    have hu := h c
    rw [read_degree c _ he,hf] at hl
    rw [read_degree c _ he, if_pos rfl,hf,count_eq_zero.mpr hn.1] at hu
    omega
  · intro v hne
    have hu := h v
    rw [read_degree v _ he,if_neg hne] at hu
    have hb' := nodup_iff_count_le_one.mp hn.2 v
    omega

theorem Model.leaves (ht : G.IsTree) (tree : Model G f m)
    (hf : 3 ≤ f) (hm : 1 ≤ m) (hn : 2 ≤ Fintype.card V) :
    G57.leaves G = f := by
  classical
  obtain ⟨c,hc,h⟩ := tree.degrees hm
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have val (v : V) : G.degree v + (if G.degree v = 1 then 1 else 0) =
      2 + (if v = c then f-2 else 0) := by
    by_cases he : v = c
    · subst v; rw [hc,if_pos rfl]; split <;> omega
    · have h₁ := h _ he
      have h₂ := G.minDegree_le_degree v
      rw [ht.minDegree_eq_one_of_nontrivial] at h₂
      rw [if_neg he]; split <;> omega
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => val v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id, G.sum_degrees_eq_twice_card_edges,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
  have := ht.card_edgeFinset
  unfold G57.leaves
  omega

end Cut.Spider

#print axioms Cut.Spider.Model.leaves
