import Cut.ScheduleLocal

/-!
Only the position and payment lists of the prescribed forest enter.
Once they satisfy the uniform bounds below, all free cutoffs and
the entire sequence of direct steps follow.
-/

namespace Cut.Opening.Prepare.Schedule
open Relation

def tol (w n : ℕ) := unit w n / 1000

def stop (U : ℕ) (px : List ℕ) (F w n l : ℕ) : Cutoff :=
  ⟨F,freeAt U px F,l,w,tol w n,0⟩

def boundary (U : ℕ) (px : List ℕ) (W : ℕ → ℤ) (n : ℕ)
    (start last : Cutoff) (t : ℕ) : Cutoff :=
  if t = start.t then start else if t = last.t then last
  else middle U px t (height W t) n

structure Data (U V k n D N B : ℕ) (px py : List ℕ) (es : List Edge)
    (start last : Cutoff) : Prop where
  size : Size n D
  slow : Slow (measured px py es) start.t last.t (speed n)
  many : ∀ t, start.t ≤ t → t ≤ last.t →
    10000*n*n + 2*N ≤ height (measured px py es) t
  room : ∀ t, start.t ≤ t → t ≤ last.t →
    80*t ≤ (B+1)*height (measured px py es) t
  space : start.t+3*n*height (measured px py es) start.t ≤ last.t
  localTest : ∀ t, start.t ≤ t → t ≤ last.t →
    let w := height (measured px py es) t
    Balance px py es t w (tol w n)
  valid : last.t ≤ U
  left : Shape start n (height (measured px py es) start.t)
  right : Shape last n (height (measured px py es) last.t)
  init : freeAt U px start.t = start.b
  final : Counts U V k px py es last
  bounds : ∀ t, start.t < t →
    let w := height (measured px py es) t
    t+2*w ≤ last.t → t+w ≤ V ∧ 2*t+w ≤ U+V-k

variable {U V k n D N B : ℕ} {px py : List ℕ} {es : List Edge}
    {start last : Cutoff} {x y : ℕ}

namespace Data

local notation "W" => measured px py es
local notation "bd" => boundary U px W n start last

variable (h : Data U V k n D N B px py es start last)
include h

theorem range : Range W start.t last.t n := by
  refine ⟨by have := h.size.large; omega,?_,h.slow⟩
  intro t a b
  linarith only [h.many t a b,Nat.zero_le N,Nat.zero_le (n*n)]

theorem positive : start.t < last.t := by
  have a := h.space
  have b := h.many start.t le_rfl (by omega)
  have hn := h.size.large
  have pn : 0 < n := by omega
  have pos : 0 < 10000*n*n := by positivity
  have q : 0 < height W start.t := by omega
  have step : 0 < 3*n*height W start.t := by positivity
  omega

theorem info (a : start.t ≤ x) (b : x ≤ last.t) :
    (bd x).t = x ∧ Shape (bd x) n (height W x) ∧
    (bd x).b + before x px = x := by
  have compare : freeAt U px x + before x px = x := by
    have := (h.localTest x a b).few
    have hv := h.valid
    unfold freeAt
    omega
  unfold boundary
  split
  · subst x
    rw [h.init] at compare
    exact ⟨rfl,h.left,compare⟩
  split
  · subst x
    rw [h.final.rank] at compare
    exact ⟨rfl,h.right,compare⟩
  have c := middle_choice (U := U) (px := px) (w := height W x)
    h.size.large (by have := h.many x a b; omega) (h.slow.nonneg x a b) rfl
  exact ⟨rfl,c.1,compare⟩

theorem stride (a : start.t ≤ x) (b : y ≤ last.t) (s : Step W n x y) :
    ∃ r q, Gap B D N r q (scalar (bd x)) (scalar (bd y)) ∧
      20*(bd y).a ≤ q ∧ ((bd y).a = 0 ∨ 8*r ≤ (bd y).a) := by
  obtain ⟨ft,fs,fr⟩ := h.info a (s.1.le.trans b)
  obtain ⟨st,ss,sr⟩ := h.info (a.trans s.1.le) b
  have bal := h.localTest x a (s.1.le.trans b)
  have size := h.many x a (s.1.le.trans b)
  have rm := h.room x a (s.1.le.trans b)
  have pos := s.1
  have len := (s.width h.range.scale).2
  have rise := bal.x.delta (a := x) (b := y) (by omega) (by omega)
  have mon := before_mono pos.le px
  refine gap h.size (by linarith only [size,Nat.zero_le N,Nat.zero_le (n*n)]) fs ss
    (h.range.adjacent a b s) (by omega) (by rw [ft,st]; exact s.2.1)
    (by rw [ft,st]; exact s.2.2) ?_ (by omega) (by rw [ft]; exact bal.deep) (by omega)
  unfold tol at rise
  omega

theorem middle_info (a : start.t < x) (b : x+2*height W x ≤ last.t) :
    Counts U V k px py es (bd x) ∧ (bd x).t ≤ U ∧ (bd x).t ≤ V ∧
    2*(bd x).t ≤ U+V-k ∧ (bd x).a ≠ 0 ∧
    (∃ n' c, Scale (measured px py es (bd x).t) (bd x).w n' (bd x).a c
      (bd x).e (bd x).t 0 ∧ (bd x).l+c = (bd x).w) := by
  have le : x ≤ last.t := by omega
  have u := h.valid
  obtain ⟨v,z⟩ := h.bounds x a b
  have w := h.many x a.le le
  have hn := h.size.large
  have pn : 0 < n := by omega
  have unitLe : unit (height W x) n ≤ height W x := Nat.div_le_self _ _
  have top : 0 < 10000*n*n := by positivity
  have pos : 0 < height W x := by omega
  have te : x ≠ last.t := by omega
  rw [boundary,if_neg a.ne',if_neg te]
  obtain ⟨_,active,sc,eq⟩ := middle_choice (U := U) (px := px)
    (w := height W x) hn (by omega) (h.slow.nonneg x a.le le) rfl
  refine ⟨?_,show x ≤ U by omega,show x ≤ V by omega,show 2*x ≤ U+V-k by omega,
    active,n,unit (height W x) n,sc,eq⟩
  apply Balance.counts (w := height W x)
  · exact h.localTest x a.le le
  all_goals (try dsimp [middle]) <;> omega

end Data
end Cut.Opening.Prepare.Schedule
