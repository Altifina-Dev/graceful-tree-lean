import Cut.MixCopiesSites
import Cut.MixOpenCopyPools

/-! The supplier at a single hub has label zero. Otherwise the
uniform bound on each hub can be made as small as the contact
threshold. -/
namespace Cut.MixCopies
open G57 MixSupply Slice MixOpen MixClose MixInput Finset Filter
open scoped Classical
noncomputable section


def Concentration (T : Tree) (C : Finset T.V) (n : ℕ) :=
  (∃ y, ∀ x ∈ C, T.R.parent x = y) ∨ ∀ y, (T.down C y).card ≤ n

theorem concentration {T : Family} {C : Sets T}
    (owners : (∀ i, ∃ y, ∀ x ∈ C i, (T i).R.parent x = y) ∨
      ∃ b, Tiny (orders T) b ∧ ∀ i y, ((T i).down (C i) y).card ≤ b i)
    {m : ℕ} (pos : 0 < m) :
    ∀ᶠ i in U, Concentration (T i) (C i) ((T i).size/m) := by
  rcases owners with one|⟨b,small,h⟩
  · exact Eventually.of_forall (fun i => .inl (one i))
  refine (small m).mono ?_
  intro i e
  right
  intro y
  apply (h i y).trans
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_comm]
  exact e.le

variable {T : Tree} {B C H P : Finset T.V} {p q : T.V → ℤ}
    {L K d n X S M : ℕ}

theorem suppliers (rooted : C ⊆ T.copies B)
    (g : LeafSites T B (C.image T.R.parent) (reserve T C) L K d H p)
    (old : Set.EqOn q p H) (owners : Concentration T C n) :
    Suppliers (⟨P,q⟩ : Board T) C n := by
  rcases owners with ⟨y,h⟩|small
  · left
    obtain ⟨v,hv,zero⟩ := g.first
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    intro x hx
    have parent := (T.mem_roots.mp (T.mem_copies.mp (rooted hx)).1).2.2
    change q (T.R.parent x) = 0
    rw [old (g.hubs parent),h x hx,← h u hu]
    exact zero
  exact .inr small

theorem sound (g : Sites T L H p) (e : Frame T H P q X S M)
    (old : Set.EqOn q p H) : (⟨P,q⟩ : Board T).Sound X S M := by
  obtain ⟨v,hv,zero⟩ := g.zero
  exact ⟨⟨empty_subset _,e.shift,e.labels,e.lengths,e.range,e.lower,e.upper,e.covers⟩,
    mem_image.mpr ⟨_,e.old hv,(old hv).trans zero⟩⟩

#print axioms concentration
#print axioms suppliers
#print axioms sound
end
end Cut.MixCopies
