import Cut.ScheduleTrace

/-!
Bound the number of direct layers by any integer rank that increases
strictly at each allowed step. Only the accounting changes in the
direct construction.
-/

namespace Cut.Opening.Prepare.Schedule.Data
open Relation

variable {U V k n D N B : ℕ} {px py : List ℕ} {es : List Edge}
    {start last : Cutoff} {x y : ℕ}

local notation "W" => measured px py es
local notation "bd" => boundary U px W n start last

def Ranked (U V k n D N B : ℕ) (px py : List ℕ) (es : List Edge)
    (start last : Cutoff) (r : ℕ → ℕ) (x : ℕ) : Prop :=
  x = last.t ∨ (x+2*height (measured px py es) x ≤ last.t ∧
    ∃ js, Checks B D N U V k px py es last js
      (boundary U px (measured px py es) n start last x) ∧
      r x + (js.length+1) ≤ r last.t)

variable (d : Data U V k n D N B px py es start last)
    (r : ℕ → ℕ) (increase : ∀ i j, start.t ≤ i → j ≤ last.t →
      Step (measured px py es) n i j → r i < r j)

local notation "ok" => Ranked U V k n D N B px py es start last r

include d increase

private theorem back_ranked (lo : start.t ≤ x) (s : Step W n x y) (endgame : ok y) : ok x := by
  have b : y ≤ last.t :=
    endgame.elim (fun eq => eq.le) (fun done => (Nat.le_add_right _ _).trans done.1)
  have lt := s.1
  obtain ⟨i,q,g,small,c⟩ := d.stride lo b s
  have len := (s.width d.range.scale).1
  have pay := increase x y lo b s
  refine Or.inr ⟨?_,?_⟩
  · rw [Nat.add_comm]
    exact (Nat.add_le_of_le_sub lt.le len).trans b
  rcases endgame with eq | ⟨le,js,cert,cost⟩
  · have final : bd y = last := by
      rw [boundary,if_neg (ne_of_gt (lo.trans_lt lt)),if_pos eq]
    rw [final] at g
    refine ⟨[],?_,?_⟩
    · rw [Checks]
      exact ⟨d.final,i,q,g⟩
    rw [eq] at pay
    simpa using Nat.succ_le_of_lt pay
  obtain ⟨p,u,v,l,ne,test⟩ := d.middle_info (lo.trans_lt lt) le
  refine ⟨bd y :: js,?_,?_⟩
  · rw [Checks]
    exact ⟨p,u,v,l,test,⟨i,q,g,small,c.resolve_left ne⟩,cert⟩
  rw [List.length_cons]
  omega

private theorem forward_ranked (walk : ReflTransGen (Step W n) start.t y)
    (endgame : ok y) : ok start.t := by
  induction walk with
  | refl => exact endgame
  | @tail x y wk s ih =>
    have lo : start.t ≤ x := by
      clear endgame ih s
      induction wk with
      | refl => exact le_rfl
      | tail _ q ih => exact ih.trans q.1.le
    exact ih (d.back_ranked r increase lo s endgame)

theorem ranked_checks : ∃ js, Checks B D N U V k px py es last js start ∧
    js.length+1 ≤ r last.t := by
  have hn := d.size.large
  have q : lower n (height W start.t) ≤ 3*height W start.t := by
    have le := Nat.mul_div_le (height W start.t) n
    have mul := Nat.mul_le_mul_right (height W start.t/n) hn
    unfold lower
    omega
  have total : start.t+n*lower n (height W start.t) ≤ last.t := by
    linarith only [d.space,Nat.mul_le_mul_left n q]
  have walk := d.range.reach le_rfl total
  have cert := d.forward_ranked r increase walk (Or.inl rfl)
  obtain ⟨_,js,check,cost⟩ := cert.resolve_left d.positive.ne
  rw [boundary,if_pos rfl] at check
  exact ⟨js,check,(Nat.le_add_left _ _).trans cost⟩

#print axioms ranked_checks

end Cut.Opening.Prepare.Schedule.Data
