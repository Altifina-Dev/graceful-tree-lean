import Cut.RestTest

/-! Make the reservations at the unique transition. -/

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

theorem change (lo : L0 ≤ t) (lt : t < u) (hi : u ≤ F) (span : t+2*height W0 t ≤ F)
    (ph : Phase goal₀ A F z P t s.held) (credit : Credit L0 z B P t s.held)
    (st : State ((bd t).site A) s) (allowed : Allowed B (flag L0 P t) s new live) :
    let b := s.hold new live
    Credit L0 z B P t b.held ∧
      ∃ A', Phase goal₀ A' F z P u b.held ∧ State ((bd t).site A') b := by
  intro b
  have up : t < F := lt.trans_le hi
  obtain ⟨ft,small,width,paths,err,len⟩ := pl.basics lo up.le
  have loc := pl.test ph credit lo up span
  have simple := Prepare.simple pl.prof.placed.partition
  have pre := loc.ranks (ph.simple simple) (ph.sorted free_sorted)
  have held := st.hold allowed
  have good : Credit L0 z B P t b.held :=
    credit.hold pl.fund st pre ft small len allowed
  refine ⟨good,?_⟩
  rcases ph with ⟨before,eq⟩ | ⟨after,f,g',r,eq⟩
  · subst A
    by_cases still : u ≤ P
    · exact ⟨_,.inl ⟨still,rfl⟩,held⟩
    obtain ⟨f,g',r⟩ := reserve_of_profile pl.prof pl.fund.deep pl.fund.big
      held.distinct.of_append_left good.early (good.few pl.fund pl.ample)
    have early := pl.fund.early
    have deep := pl.fund.deep
    refine ⟨trim goal₀ b.held f g',.inr ⟨by omega,f,g',r,rfl⟩,?_⟩
    rw [r.site_eq deep (by omega) (by omega) pre (by omega) err]
    exact held
  · have eq' : new = [] ∧ live = s.active := by
      simpa [Allowed,flag,after] using allowed
    have stay : b.held = s.held := by simp [b,Boundary.hold,eq'.1]
    refine ⟨A,.inr ⟨after.trans lt,f,g',?_,?_⟩,held⟩
    · rw [stay]; exact r
    rw [stay]; exact eq

theorem finish (lo : L0 ≤ t) (step : Step W0 n t F)
    (ph : Phase goal₀ A F z P t s.held)
    (cr : Credit L0 z B P t s.held) (st : State ((bd t).site A) s) :
    Geometry B D N goal₀ true [] s := by
  have data := pl.prof.data
  have lt := step.1
  obtain ⟨len,up⟩ := step.width data.range.scale
  have last : P < t := by
    have := (pl.prof.localTest t lo lt.le).deep
    have := pl.fund.deep
    have := pl.fund.big
    have := pl.fund.early
    omega
  obtain ⟨_,f,g',r,eq⟩ := ph.resolve_left (fun h => last.not_ge h.1)
  subst A
  have terminal : 8*s.held.length ≤ (last₀).e := pl.fund.terminal _ cr.small
  obtain ⟨radius,q,ok,slack⟩ := finish_gap data lo step
  have few : s.held.length ≤ radius := by
    have he : (last₀).e ≤ radius := ok.there
    omega
  have lower : (2*n+30)*height W0 t ≤ n*((last₀).t-(bd t).t) := by
    rw [(pl.basics lo lt.le).1]
    exact step.2.1
  have move := move_room pl.prof.size.large (data.range.many t lo lt.le)
    (data.info lo lt.le).2.1 lower ok few
  have loc := pl.test (.inr ⟨last,f,g',r,rfl⟩) cr lo lt (by omega)
  exact finish_geometry (end_of_profile pl.prof r terminal) (removed_of_profile pl.prof r)
    (Prepare.simple pl.prof.placed.partition) free_sorted st loc ok slack few move

end Plan
end Cut.Opening.Prepare.Rest
