import Cut.MixForestFinite

/-!
The degree bound for the windows precedes the choice of the
spacing. The separate bound for the track neighborhoods may be
larger, since it is used only after choosing the spacing.
-/

namespace Cut.MixForest
open G57 MixSupply MixClose MixOpen MixPlace MixInput Slice Finset Filter
open scoped Classical
noncomputable section

universe v

def Realize :=
  ∀ {T : Tree.{v}} {B A E C : Finset T.V} {D d g : ℕ},
    3 ≤ d → Disjoint A E →
    T.Separated 20 (A ∪ E) → T.Separated 20 C →
    (∀ x ∈ A ∪ E, ∀ y ∈ C, ¬ T.Reach 10 x y) →
    (∀ x ∈ A ∪ E, x ∈ T.leaf ∧ T.Clear B D 20 x) →
    (∀ x ∈ C, T.G.degree x = d) →
    6*(T.size/g) ≤ A.card → 6*(T.size/g) ≤ E.card → 6*(T.size/g) ≤ C.card →
    Supply T g (4*(D+1))

variable {T : Family.{v}} {B : Sets T}

theorem separated (realize : Realize.{v}) (a : Mixed T) (h : Forest T B) :
    ∃ g bias : ℕ, 0 < g ∧ ∀ᶠ i in U, (T i).size ≤ 2*g*((T i).size/g) ∧
      Supply (T i) g bias := by
  obtain ⟨A,E,C,D,d,deg,many,few,large,data⟩ := h.supply
  obtain ⟨g,gp,grow⟩ := (many.min (few.min large)).portion a.grows 6
  refine ⟨g,4*(D+1),gp,grow.mono ?_⟩
  rintro i ⟨order,le⟩
  obtain ⟨a₁,rest⟩ := le_min_iff.mp le
  obtain ⟨a₂,a₃⟩ := le_min_iff.mp rest
  obtain ⟨dis,sep,sp,far,good,high⟩ := data i
  exact ⟨order,realize deg dis sep sp far good (fun y hy => (high y hy).1) a₁ a₂ a₃⟩

theorem sites {E : Sets T} {d L : ℕ} (a : Mixed T) (h : Hubs T B)
    (par : ParityPool T E d) (lp : 0 < L) (u : ℕ) :
    ∃ K : ℕ, ∀ᶠ i in U, ∃ H p, LeafSites (T i) (B i) {(T i).R.root} univ L K u H p ∧
      Parity (T i) H d := by
  obtain ⟨K,_,event⟩ :=
    leaf_cutoff (A := fun i => {(T i).R.root}) (F := fun _ => univ) (k := 0)
      a h lp (Eventually.of_forall fun i =>
        ⟨singleton_subset_iff.mpr (h.root i),singleton_nonempty _⟩)
      (Eventually.of_forall fun _ => subset_univ _) par.1
      (fun _ _ => Eventually.of_forall fun _ => unprotected _ _ _) u
  refine ⟨K,(event.and par.2.2).mono ?_⟩
  rintro i ⟨⟨H,p,v,m⟩,hp⟩
  exact ⟨H,p,v,hp H m⟩

#print axioms separated
#print axioms sites

end
end Cut.MixForest
