import Cut.MixOpenCounts

/-!
Each mobile edge with different endpoint seeds touches a window
position. Counting once at every such position gives at most four
times the window degree bound per window.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

def bill (x y : ↥m) :=
  if Edge.mobile x y ∈ a.s then Edge.mobile x y else Edge.mobile y x

def incident (g : Fin w × Pos path) :=
  let x := a.slot g.1 g.2
  (MixWeight.verticesAt a.s x).image (a.bill x)

theorem separate (x y : ↥m) (ne : a.L.seed x ≠ a.L.seed y) :
    a.win.Inside x ∨ a.win.Inside y := by
  by_contra! h
  have off (z : ↥m) (hz : ¬ a.win.Inside z) : a.L.seed z = none :=
    a.unmarked fun i j eq => hz ⟨i,j,Subtype.ext eq.symm⟩
  exact ne ((off _ h.1).trans (off _ h.2).symm)

theorem covered : a.s.filter (fun g => a.L.tag g = .separate) ⊆
    univ.biUnion a.incident := by
  intro g hg
  obtain ⟨hit,t⟩ := mem_filter.mp hg
  cases g with
  | contact => contradiction
  | mobile x y =>
    have ne : a.L.seed x ≠ a.L.seed y := by
      intro eq
      rw [Layout.tag,if_pos eq] at t
      contradiction
    rcases a.separate x y ne with ⟨i,j,rfl⟩|⟨i,j,rfl⟩
    · exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_image.mpr
        ⟨y,mem_filter.mpr ⟨mem_univ _,.inl hit⟩,if_pos hit⟩⟩
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,.inr hit⟩,if_neg (a.once _ _ hit)⟩⟩

theorem bias (lab : Set.InjOn F.p F.P) : a.p.s ≤ 4*D*Fintype.card (Fin w) := by
  have cmp (g : Fin w × Pos path) : (a.incident g).card ≤ D := by
    let x := a.slot g.1 g.2
    have cap : (near T.R (m ∪ F.P) x.val).card ≤ D :=
      (near_degree _ _ _).trans (a.temp.degree _ _)
    rw [← a.combined lab] at cap
    exact card_image_le.trans ((Nat.le_add_right _ _).trans cap)
  have size := card_biUnion_le_card_mul univ a.incident D (fun g _ => cmp g)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at size
  apply ((card_le_card a.covered).trans size).trans
  rw [Fintype.card_fin,mul_assoc,mul_comm w]
  have low : MixWeight.arity path ≤ 4 := by cases path <;> decide
  exact Nat.mul_le_mul_right w (Nat.mul_le_mul_right _ low)

end Pattern

#print axioms Pattern.bias

end
end Cut.MixOpen
