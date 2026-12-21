import Cut.RestPhase

/-! Construct the rank tests for each working list. -/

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

theorem first_size : 2 ≤ l ∧ 0 < L0 := by
  have hn := pl.prof.size.large
  have pn : 0 < n := by omega
  have sq : 0 < n*n := by positivity
  have hl := pl.prof.long
  refine ⟨by omega,?_⟩
  have hp : 0 < l := by omega
  change 0 < (2*d+1)*l*l
  positivity

omit pl in
theorem middle_at (lo : L0 < t) (hi : t < F) :
    bd t = middle U px t (height W0 t) n := by
  have end_ne : t ≠ (last₀).t := hi.ne
  rw [boundary,if_neg lo.ne',if_neg end_ne]

theorem test (ph : Phase goal₀ A F z P u xs) (credit : Credit L0 z B P t xs)
    (lo : L0 ≤ t) (hi : t < F) (span : t+2*height W0 t ≤ F) :
    (bd t).Local A := by
  have part := pl.prof.placed.partition
  by_cases eq : L0 = t
  · have := pl.first_size.2
    have kill := credit.first (by omega)
    rw [length_eq_zero_iff.mp kill] at ph
    have same : A = goal₀ := by
      rcases ph with ⟨_,r⟩ | ⟨_,_,_,_,r⟩
      · exact r
      simpa [trim,unused] using r
    rw [boundary,if_pos eq.symm,same]
    exact (pl.prof.bottom.start part).localBounds free_sorted pl.first_size.1
  have gt := lt_of_le_of_ne lo eq
  have simple := Prepare.simple part
  have back := ph.remaining simple (marks_sub (profile_finish pl.prof)) (pl.clear lo span)
  have pay := pl.fund.charge t xs.length lo hi.le credit.rank credit.small credit.first
  have plenty := pl.prof.data.range.many t lo hi.le
  have hs := pl.prof.size.large
  have pn : 0 < n := by omega
  have pw : 0 < 100*n*n := by positivity
  have u₀ : F ≤ U := pl.prof.data.valid
  obtain ⟨v₀,z₀⟩ := pl.prof.data.bounds t gt span
  have ne : unit (height W0 t) n ≤ height W0 t := Nat.div_le_self _ _
  rw [middle_at gt hi]
  apply Remaining.localTest (w := height W0 t) back part (ph.simple simple)
  · exact pl.prof.localTest t lo hi.le
  all_goals (try dsimp [middle]) <;> (try unfold tol at pay) <;> omega

end Plan
end Cut.Opening.Prepare.Rest
