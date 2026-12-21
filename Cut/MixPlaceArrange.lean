import Cut.MixPlaceOutstanding
import Cut.MixWeightInputs

/-!
Choose the proposals that are allowed into the selection theorem.
The same second cutoff controls the off-list contacts and the
pending parents, with no lower bound on a listed site's load.
-/

namespace Cut.MixPlace.Roster
open MixWeight MixSelect Finset
open scoped Classical
noncomputable section

variable {V J C W Z : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [DecidableEq C] {M B N L D b n u k : ℕ} {P : Plan V J C W path}
    (f : Roster P Z N L) {ε c : ℝ} (h : P.Accurate ε u k c)
    {zero : Bool} (bun : zero = true → P.Bundled) (hb : 0 < B) (eq : P.d.H = M+1)

def arrange (D b : ℕ) : Setting P ↥(f.picked D) M B where
  site := f.offset D
  simple := f.inj D
  positive := hb
  range := eq
  zero := zero
  bundled := bun
  keep := Setting.allow P M B (width L D) (f.banned D b)
  scale := retain ε
  pos := retain_nonneg h.tiny
  small := retain_le h.pos.le

theorem fits (D b : ℕ) : (f.arrange h bun hb eq D b).Affordable :=
  ⟨h.toPrecision.affordable.1,h.toPrecision.affordable.2⟩

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C]

theorem exceptions (D : ℕ) (off : f.tiny n) (room : N ≤ b*(n+1)) :
    (f.arrange h bun hb eq D b).Exceptions (exceptional P zero n) := by
  refine Setting.exceptions _ rfl f.early ?_ ?_
  · intro x a arc m un
    have le := f.rare off room x a arc m un
    rw [exceptional,if_pos le]
    exact mem_filter.mpr ⟨mem_univ _,arc⟩
  intro z x v
  exact left_over bun n z x (f.offset D v)

theorem loss (D b : ℕ) :
    (f.arrange h bun hb eq D b).loss ≤
      ((∑ v ∈ f.medium D b, f.w v) : ℕ) + (border M B (width L D)).card * (2:ℝ) :=
  ((f.arrange h bun hb eq D b).loss_bound (f.fits h bun hb eq D b) rfl).trans
    (add_le_add (Nat.cast_le.mpr (f.budget D b)) le_rfl)

#print axioms exceptions
#print axioms loss

end
end Cut.MixPlace.Roster
