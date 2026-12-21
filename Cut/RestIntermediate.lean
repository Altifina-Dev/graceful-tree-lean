import Cut.RestChange

/-! A proper intermediate step of the outer path cover. -/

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

theorem at_middle (lo : L0 < t) (hi : t < F) (span : t+2*height W0 t ≤ F)
    (credit : Credit L0 z B P t xs) :
    let j := bd t
    8*xs.length ≤ j.e ∧ j.a ≠ 0 ∧
    Scale (widthAt j.t (goal₀).x (goal₀).y (goal₀).sums) j.w n j.a
      (unit j.w n) j.e j.t xs.length ∧ j.l+unit j.w n = j.w := by
  have data := pl.prof.data
  have part := pl.prof.placed.partition
  have many := (pl.prof.width t lo.le hi.le).2.1
  have num : 10000*n*n ≤ height W0 t := by
    linarith only [many,Nat.zero_le N,Nat.zero_le (n*n)]
  obtain ⟨_,active,scale,chosen⟩ :=
    middle_choice (U := U) (px := px) (w := height W0 t) pl.prof.size.large num
      (data.slow.nonneg t lo.le hi.le) rfl
  have x : t ≤ U := hi.le.trans data.valid
  obtain ⟨y,z'⟩ := data.bounds t lo span
  have wid := measured_eq part x (by omega) (by omega)
  obtain ⟨few,charge⟩ := pl.fund.charge t xs.length lo.le hi.le credit.rank credit.small credit.first
  rw [middle_at lo hi]
  refine ⟨few,active,?_,chosen⟩
  have test : Scale (widthAt t (goal₀).x (goal₀).y (goal₀).sums)
      (height W0 t) n (height W0 t/(2*n)) (unit (height W0 t) n)
      (tol (height W0 t) n) t xs.length := by
    rw [← wid]
    exact ⟨scale.lower,scale.upper,scale.small,scale.many,scale.trial,scale.decrease,
      scale.sparse,charge⟩
  exact test

theorem strip (flag₀ : Bool) (lo : L0 ≤ t) (step : Step W0 n t u)
    (hi : u < F) (span : u+2*height W0 u ≤ F)
    (ph : Phase goal₀ A F z P u s.held)
    (cr : Credit L0 z B P t s.held) (st : State ((bd t).site A) s) :
    let i := (bd t).site A
    let j := (bd u).site A
    ∃ (r q : ℕ) (x y z' moved core ms : List ℕ), Between i j x y z' ∧
      let p := i.strip j r q x y z'
      N ≤ p.N ∧ p.Fits B (p.N/D) flag₀ s ms.length moved core ∧
      LocalWidth s p ms j.u j.a j.e ∧ s.held.length + ms.length = 2*j.l ∧
      j.l+2*j.e ≤ j.t := by
  intro i j
  have data := pl.prof.data
  have hg := Prepare.simple pl.prof.placed.partition
  have simple := ph.simple hg
  have sorted := ph.sorted free_sorted
  have lt := step.1
  have len := (step.width data.range.scale).1
  have ttest := pl.test ph cr lo (lt.trans hi) (by omega)
  have carry := cr.mono lt.le
  have up := lo.trans_lt lt
  have utest := pl.test ph carry up.le hi span
  have pre := ttest.ranks simple sorted
  obtain ⟨few,active,sc,choice⟩ := pl.at_middle up hi span carry
  obtain ⟨r,q,h,small,large⟩ := data.stride lo hi.le step
  have gap := h.on_lists A
  obtain ⟨x,y,z',bet⟩ := ttest.between simple sorted gap
  have rem := ph.remaining hg (marks_sub (profile_finish pl.prof)) (pl.clear up.le span)
  have rem' : Remaining goal₀ A (bd u).t s.held.length := by
    rw [(pl.basics up.le hi.le).1]
    exact rem
  obtain ⟨ms,size,width⟩ := rem'.width utest simple hg sorted pre st gap bet small
    (large.resolve_left active) (by omega) sc choice
  have hr : s.held.length ≤ r := (show s.held.length ≤ (bd u).e by omega).trans gap.there
  obtain ⟨moved,core,fit⟩ := fits gap flag₀ pre (utest.ranks simple sorted) bet st hr size
  refine ⟨r,q,x,y,z',moved,core,ms,bet,?_,fit,width,size,gap.arriving.1⟩
  exact gap.large.trans (by simp only [Strip.N,Site.strip,i]; omega)

end Plan
end Cut.Opening.Prepare.Rest
