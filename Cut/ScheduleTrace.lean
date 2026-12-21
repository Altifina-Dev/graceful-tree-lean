import Cut.ScheduleData

/-!
Each walk now gives an actual sequence satisfying all the scalar
tests. A lower bound on the width controls the number of layers.
-/

namespace Cut.Opening.Prepare.Schedule
open Relation

private theorem forward {W : ℕ → ℤ} {n i j : ℕ}
    (walk : ReflTransGen (Step W n) i j) : i ≤ j := by
  induction walk with
  | refl => exact le_rfl
  | tail _ s ih => exact ih.trans s.1.le

namespace Data

variable {U V k n D N B Z : ℕ} {px py : List ℕ} {es : List Edge}
    {start last : Cutoff} {x y : ℕ}

local notation "W" => measured px py es
local notation "bd" => boundary U px W n start last

def Ready (U V k n D N B Z : ℕ) (px py : List ℕ) (es : List Edge)
    (start last : Cutoff) (x : ℕ) : Prop :=
  x = last.t ∨ (x+2*height (measured px py es) x ≤ last.t ∧
    ∃ js, Checks B D N U V k px py es last js
      (boundary U px (measured px py es) n start last x) ∧
      x+Z*(js.length+1) ≤ last.t)

local notation "ok" => Ready U V k n D N B Z px py es start last

variable (h : Data U V k n D N B px py es start last)
    (hz : ∀ t, start.t ≤ t → t ≤ last.t → Z ≤ 2*height (measured px py es) t)

include h hz

#print axioms stride
#print axioms Step.width
#print axioms middle_info

private theorem back (lo : start.t ≤ x) (s : Step W n x y) (endgame : ok y) : ok x := by
  have b : y ≤ last.t := by
    exact endgame.elim (fun eq => eq.le) (fun done => (Nat.le_add_right _ _).trans done.1)
  have lt := s.1
  obtain ⟨r,q,g,small,c⟩ := h.stride lo b s
  have len := (s.width h.range.scale).1
  have pay := hz x lo (lt.le.trans b)
  unfold Ready at endgame ⊢
  refine Or.inr ⟨?_,?_⟩
  · rw [Nat.add_comm]
    exact (Nat.add_le_of_le_sub (s.1.le) len).trans b
  rcases endgame with eq | ⟨le,js,cert,cost⟩
  · have final : bd y = last := by
      rw [boundary,if_neg (ne_of_gt (lo.trans_lt lt)),if_pos eq]
    rw [final] at g
    refine ⟨[],?_,?_⟩
    · rw [Checks]
      exact ⟨h.final,r,q,g⟩
    simp only [List.length_nil,zero_add,mul_one]
    rw [Nat.add_comm]
    exact (Nat.add_le_of_le_sub lt.le (pay.trans len)).trans b
  obtain ⟨p,u,v,d,ne,test⟩ := h.middle_info (lo.trans_lt lt) le
  refine ⟨bd y :: js,?_,?_⟩
  · rw [Checks]
    exact ⟨p,u,v,d,test,⟨r,q,g,small,c.resolve_left ne⟩,cert⟩
  rw [List.length_cons,Nat.mul_succ,Nat.add_comm (Z*_ : ℕ) Z,← Nat.add_assoc]
  have here : x+Z ≤ y := by rw [Nat.add_comm]; exact Nat.add_le_of_le_sub lt.le (pay.trans len)
  exact (Nat.add_le_add_right here _).trans cost

private theorem trace (walk : ReflTransGen (Step W n) start.t y)
    (endgame : ok y) : ok start.t := by
  induction walk with
  | refl => exact endgame
  | tail wk s ih => exact ih (h.back hz (forward wk) s endgame)

theorem checks : ∃ js, Checks B D N U V k px py es last js start ∧
    start.t+Z*(js.length+1) ≤ last.t := by
  have hn := h.size.large
  have p := h.positive
  have q : lower n (height W start.t) ≤ 3*height W start.t := by
    have le := Nat.mul_div_le (height W start.t) n
    have mul := Nat.mul_le_mul_right (height W start.t/n) hn
    unfold lower
    omega
  have total : start.t+n*lower n (height W start.t) ≤ last.t := by
    linarith only [h.space,Nat.mul_le_mul_left n q]
  have walk := h.range.reach le_rfl total
  have cert := h.trace hz walk (Or.inl rfl)
  obtain ⟨_,js,check,cost⟩ := cert.resolve_left p.ne
  rw [boundary,if_pos rfl] at check
  exact ⟨js,check,cost⟩

#print axioms checks

end Data
end Cut.Opening.Prepare.Schedule
