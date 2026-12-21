import Cut.MixWeightExternal

/-! Identify the actual oriented edges of the forest corresponding
to successive positions. Their orientation can differ from the
chosen traversal direction of a window. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

abbrev Step (path : Bool) :=
  {t : Pos path × Pos path // t.2.val = t.1.val + 1}

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable [DecidableEq V] (s : Finset (Edge V))

def link (t : W × Step path) : Edge V :=
  let x := U.slot t.1 t.2.val.1
  let y := U.slot t.1 t.2.val.2
  if Edge.mobile x y ∈ s then Edge.mobile x y else Edge.mobile y x

theorem link_cases (t : W × Step path) :
    U.link s t = .mobile (U.slot t.1 t.2.val.1) (U.slot t.1 t.2.val.2) ∨
    U.link s t = .mobile (U.slot t.1 t.2.val.2) (U.slot t.1 t.2.val.1) := by
  simp only [link]
  split <;> simp

theorem link_mem (h : U.Fits s) (t : W × Step path) : U.link s t ∈ s := by
  simp only [link]
  split
  · assumption
  exact Or.resolve_left (h.consecutive _ _ _ t.2.property) (by assumption)

theorem link_inj : Function.Injective (U.link s) := by
  intro t u e
  have a := t.2.property
  have b := u.2.property
  rcases U.link_cases s t with m|m <;> rcases U.link_cases s u with n|n <;>
    rw [m,n] at e <;> obtain ⟨f,g⟩ := Edge.mobile.inj e <;>
    obtain ⟨w,i⟩ := U.inj f <;> obtain ⟨_,j⟩ := U.inj g
  · exact Prod.ext w (Subtype.ext (Prod.ext i j))
  · rw [i,j] at a
    omega
  · rw [i,j] at a
    omega
  exact Prod.ext w (Subtype.ext (Prod.ext j i))

theorem off_link (h : U.Fits s) {g : Edge V} (m : g ∈ s)
    (n : ∀ t, U.link s t ≠ g) : U.External g := by
  cases g with
  | contact _ _ => trivial
  | mobile x y =>
    by_cases b : U.Inside x
    · obtain ⟨w,i,rfl⟩ := b
      rcases (h.respect _ m).1 w i rfl with ⟨j,r,rfl⟩|⟨_,out⟩
      · rcases r with r|r
        · exact (n (w,⟨(i,j),r.symm⟩) (by simp only [link,if_pos m])).elim
        · exact (n (w,⟨(j,i),r.symm⟩)
            (by simp only [link,if_neg (h.oriented _ _ m)])).elim
      exact Or.inr out
    exact Or.inl b

theorem link_read (t : W × Step path) (z : V → ℤ) :
    (U.link s t).read z =
      |z (U.slot t.1 t.2.val.2) - z (U.slot t.1 t.2.val.1)| := by
  rcases U.link_cases s t with e|e
  · rw [e,Edge.read]
  rw [e,Edge.read,abs_sub_comm]

#print axioms link_inj
#print axioms off_link
end Windows

end Cut.MixWeight
