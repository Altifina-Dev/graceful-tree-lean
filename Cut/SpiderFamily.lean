import Cut.ArmLeaves
import Cut.Realize

/-! The finite and uniform asymptotic statements with the leaf count and edge
count used in the main theorem. No graceful labeling assumption is needed. -/
namespace Cut.Spider
open Real

def Lower {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) :=
  sigma G = ⊤ ∨ ∃ r : ℕ, sigma G = ↑r ∧
    (π^2 / 12 - ε) * (G57.leaves G : ℝ)^2 ≤
      ((Fintype.card V-1 : ℕ):ℝ) * (1+(r:ℝ))

theorem family :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
    ∀ N f : ℕ, 3 ≤ f → f ≤ N →
      ∃ (G : SimpleGraph (Fin (N+1))) (_ : DecidableRel G.Adj),
        G.IsTree ∧ Model G f (N/f) ∧ G57.leaves G = f ∧
        (↑(min (f^2) (N*(N-f))) : ℕ∞) ≤ (↑(7*N) : ℕ∞) * (1+sigma G) ∧
        (K*f ≤ N → Lower G ε) := by
  intro ε hε
  obtain ⟨K,hK⟩ := uniform.{0} ε hε
  refine ⟨K,?_⟩
  intro N f hf hn
  obtain ⟨G,hd,ht,tree⟩ := exists_balanced N f hf hn
  have hc : 2 ≤ Fintype.card (Fin (N+1)) := by rw [Fintype.card_fin]; omega
  have hm : 1 ≤ N / f := (Nat.le_div_iff_mul_le (by omega : 0 < f)).mpr (by simpa)
  have hl := Model.leaves ht tree hf hm hc
  refine ⟨G,hd,ht,tree,hl,?_,?_⟩
  · simpa only [Fintype.card_fin,Nat.add_sub_cancel] using sigma_bound ht tree hm hc
  · intro hg
    unfold Lower
    rw [hl]
    exact hK ht tree hf (by simpa only [Fintype.card_fin,Nat.add_sub_cancel])

end Cut.Spider

#print axioms Cut.Spider.family
