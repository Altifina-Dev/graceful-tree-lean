import Cut.RestIntermediate

/-! The outer route, including the single change of lists. -/

namespace Cut.Opening.Prepare.Rest
open List Exchange Schedule

variable {G A : Goal} {F z P t u n B D N L : ℕ} {xs : List ℕ}
variable {U V p k d l g m : ℕ} {Δ : ℤ} {px py pm : List ℕ} {es : List Edge}
    {s : Boundary} {new live : List ℕ}

namespace Plan

local notation "W0" => measured px py es
local notation "goal₀" => free U V p k px py pm es
local notation "last₀" => stop U px F (height W0 F) n z
local notation "L0" => Cutoff.t (first d l)
local notation "bd" => boundary U px W0 n (first d l) last₀

variable (pl : Plan U V p k B D N d l F z g n P Δ m px py pm es)
include pl

theorem geometry {flags : List Bool} (walk : Route W0 L0 F n P t flags)
    (ph : Phase goal₀ A F z P t s.held)
    (cr : Credit L0 z B P t s.held) (st : State ((bd t).site A) s) :
    Geometry B D N goal₀ true flags s := by
  induction walk generalizing A s with
  | last lo step => exact pl.finish lo step ph cr st
  | @next x y flags lo step next ih =>
    rw [Geometry]
    intro new live allow
    have hn := pl.prof.data.range.scale
    obtain ⟨_,hi,span⟩ := next.span hn
    have lt := step.1
    have len := (step.width hn).1
    obtain ⟨paid,A',ph',state⟩ := pl.change lo step.1 hi.le (by omega) ph cr st allow
    obtain ⟨r,q,xs,ys,zs,moved,core,ms,bet,big,fit,wide,size,check⟩ :=
      pl.strip (flag L0 P x) lo step hi span ph' paid state
    let i := (bd x).site A'
    let j := (bd y).site A'
    refine ⟨i.strip j r q xs ys zs,moved,core,ms,j.u,j.a,j.e,big,fit,wide,?_⟩
    intro keep part marks perm plen _ block num band marked fresh _
    exact ih ph' (paid.mono step.1.le)
      (state.next bet check size perm plen block num band marked fresh)

theorem start {h T a H : ℕ} (limit : Lengths W0 L0 F h T a H P) :
    ∃ flags, Geometry B D N goal₀ true flags (squareStart d l) ∧
      directCount flags+1 ≤ 3*h+H+3 := by
  have data := pl.prof.data
  have hn := pl.prof.size.large
  have p : L0 < F := data.positive
  have q : lower n (height W0 L0) ≤ 3*height W0 L0 := by
    have le := Nat.mul_div_le (height W0 L0) n
    have mul := Nat.mul_le_mul_right (height W0 L0/n) hn
    unfold lower
    omega
  have space : L0 + 3*n*height W0 L0 ≤ F := data.space
  have total : L0+n*lower n (height W0 L0) ≤ F := by
    linarith only [space,Nat.mul_le_mul_left n q]
  obtain ⟨flags,rt⟩ := routes (P := P) p (data.range.reach le_rfl total)
  have st := (pl.prof.bottom.start pl.prof.placed.partition).state free_sorted pl.first_size.1
  have le : (first d l).l ≤ L0 := Nat.le_mul_of_pos_right _ (by have := pl.first_size; omega)
  have init : State ((bd L0).site goal₀) (squareStart d l) := by
    rw [boundary,if_pos rfl]
    exact from_direct st le
  have credit : Credit L0 z B P L0 [] := by constructor <;> simp
  exact ⟨flags,pl.geometry rt (empty _ _ _ _ _) credit init,rt.bound limit data.range.scale⟩

#print axioms start

end Plan
end Cut.Opening.Prepare.Rest
