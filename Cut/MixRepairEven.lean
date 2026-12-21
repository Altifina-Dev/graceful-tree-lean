import Cut.MixRepairOdd

/-!
The endpoint parity condition leaves either zero or two odd
column errors. One interchanged row suffices in the latter case.
Bound each remaining error by the sum of at most three column
bounds, using the number of tagged entries.
-/

namespace Cut.MixRepair
open Rotation List

variable {path : Bool} {K M : ℤ} {owner : Port → Pot} {pool js : List Port} {e : Edge}

private theorem third (h : CorrectParity true js) (ne : ¬ EvenErrors true js) :
    ∃ e ∈ lengths true, ∀ d ∈ lengths true,
      err true js d%2 = if d = e then 0 else 1 := by
  simp only [CorrectParity,if_true] at h
  have bad : ¬ (err true js first%2 = 0 ∧ err true js middle%2 = 0 ∧
      err true js last%2 = 0) := by
    rintro ⟨x,y,z⟩
    apply ne
    intro d hd
    simp [lengths] at hd
    rcases hd with rfl|rfl|rfl <;> assumption
  have one : err true js first%2 = 0 ∨ err true js middle%2 = 0 ∨ err true js last%2 = 0 := by
    omega
  have a : first ≠ middle := by decide
  have b : first ≠ last := by decide
  have c : middle ≠ last := by decide
  rcases one with x|y|z
  · refine ⟨first,by decide,?_⟩
    simp [lengths,a.symm,b.symm]
    omega
  · refine ⟨middle,by decide,?_⟩
    simp [lengths,a,c.symm]
    omega
  · refine ⟨last,by decide,?_⟩
    simp [lengths,b,c]
    omega

theorem make_even (h : 10000 ≤ M) (small : 100*K ≤ M)
    (o : Ordinary path K (Good path M) owner pool) (choice : OddChoice path M pool)
    (parity : CorrectParity path js) :
    ∃ taken left us, pool.Perm (taken ++ left) ∧ taken.length ≤ 1 ∧
      Added path M owner taken us ∧ EvenErrors path (js ++ us) := by
  by_cases ev : EvenErrors path js
  · exact ⟨[],pool,[],Perm.refl _,by decide,Added.empty ..,by simpa using ev⟩
  cases path
  · exact (ev (by simpa [EvenErrors,lengths,CorrectParity] using parity)).elim
  obtain ⟨e,he,eq⟩ := third parity ev
  obtain ⟨taken,left,us,p,c,r,k⟩ := swap_one h small o choice he
  refine ⟨taken,left,us,p,c.le,r,?_⟩
  intro d hd
  rw [err_append]
  have := (eq _ hd).trans (k _ hd).symm
  omega

private theorem amount_bound (h : 10000 ≤ M) (valid : ∀ z ∈ js, Good path M z) (e : Edge) :
    |amount js e| ≤ 50*js.length*(M/100) := by
  induction js with
  | nil => simp [amount,extract]
  | cons z js ih =>
    obtain ⟨d,x⟩ := z
    specialize ih fun _ hz => valid _ (mem_cons_of_mem _ hz)
    have m : 100*|x| ≤ 49*M := (valid _ mem_cons_self).2.1
    have eq : 50*(((js.length+1 : ℕ) : ℤ))*(M/100) =
        50*js.length*(M/100)+50*(M/100) := by push_cast; ring
    rw [length_cons,eq,amount,extract_cons]
    unfold amount at ih
    simp only [abs_eq_max_neg] at ih m ⊢
    split
    · rw [sum_cons]
      omega
    · omega

theorem error_bound (h : 10000 ≤ M) (valid : ∀ z ∈ js, Good path M z) (e : Edge) :
    |err path js e| ≤ 150*js.length*(M/100) := by
  have step (x : Point) : |totalsFrom path js x| ≤ 50*js.length*(M/100) := by
    cases x
    · have := amount_bound h valid first
      rw [abs_eq_max_neg] at this
      simp only [totalsFrom,abs_zero]
      omega
    · exact amount_bound h valid _
    · rw [totalsFrom]
      split
      · exact amount_bound h valid _
      · rw [abs_neg]
        exact amount_bound h valid _
    · exact amount_bound h valid _
  have x := step e.1
  have y := step e.2
  have z := amount_bound h valid e
  have eq : 150*(js.length:ℤ)*(M/100) = 3*(50*js.length*(M/100)) := by ring
  rw [eq]
  simp only [err,Rotation.read,Rotation.col,abs_eq_max_neg] at x y z ⊢
  omega

#print axioms make_even
#print axioms error_bound

end Cut.MixRepair
