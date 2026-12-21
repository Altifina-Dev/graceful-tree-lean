import Cut.CountCenter
import Cut.CountBox

/-!
Recover all labels from the displacement vector, its center and
the label of a single root. The bound counts even named vertices.
-/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

open Real

omit [DecidableRel T.Adj] in
theorem recover (ht : T.IsTree) {f g : Label V} {t : ℕ}
    (eq : ∀ e : T.edgeSet, displacement f t e.val = displacement g t e.val)
    {x : V} (root : f x = g x) : f = g := by
  ext y
  obtain ⟨p⟩ := ht.isConnected x y
  induction p with
  | nil => exact congrArg Fin.val root
  | @cons u v w h p ih =>
    have e := eq ⟨s(u,v),T.mem_edgeSet.mpr h⟩
    change ((f u).val : ℤ) + (f v).val - t = ((g u).val : ℤ) + (g v).val - t at e
    rw [root] at e
    exact ih (Fin.ext (by omega))

theorem encoding_bound (ht : T.IsTree) (hn : Fintype.card V = N+1)
    {a : ℝ} (ha : 1 ≤ a) (s : Finset (Label V))
    (h : ∀ f ∈ s, ∃ t ≤ 2*N, ∑ e : T.edgeSet, (displacement f t e.val : ℝ)^2 ≤
        (N : ℝ) * a^2) :
    (s.card : ℝ) ≤ ((2*(N : ℝ)+1)*(N+1))*(exp N * (4*a)^N) := by
  classical
  have ec : Fintype.card T.edgeSet = N := by
    rw [← SimpleGraph.edgeFinset_card]
    have := ht.card_edgeFinset
    omega
  obtain ⟨x⟩ := ht.isConnected.nonempty
  have h' (f : Label V) : ∃ t, f ∈ s → t ≤ 2*N ∧
      ∑ e : T.edgeSet, (displacement f t e.val : ℝ)^2 ≤ (N : ℝ) * a^2 := by
    by_cases he : f ∈ s
    · obtain ⟨t,th,te⟩ := h f he
      exact ⟨t,fun _ => ⟨th,te⟩⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose t prop using h'
  let d (f : Label V) (e : T.edgeSet) := displacement f (t f) e.val
  let g (f : Label V) := ((t f, f x), d f)
  have hg : Function.Injective g := by
    intro f f' hh
    simp only [g,Prod.mk.injEq] at hh
    refine recover ht (t := t f') ?_ hh.1.2
    intro e
    rw [← hh.1.1]
    have he := congrFun hh.2 e
    unfold d at he
    rw [← hh.1.1] at he
    exact he
  have sub : s.image g ⊆ ((range (2*N+1)) ×ˢ univ) ×ˢ (s.image d) := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (prop f hf).1),mem_univ _⟩,mem_image.mpr ⟨f,hf,rfl⟩⟩
  have bd := card_le_card sub
  rw [card_image_of_injective _ hg,card_product,card_product,card_range,card_univ,
    Fintype.card_fin,hn] at bd
  have bound := box_bound ha (s.image d) (by
    intro u hu
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
    rw [ec]
    exact (prop f hf).2)
  rw [ec] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (show 0 ≤
    (2*(N : ℝ)+1)*(N+1) by positivity))
  exact_mod_cast bd

#print axioms encoding_bound

end Cut.Count
