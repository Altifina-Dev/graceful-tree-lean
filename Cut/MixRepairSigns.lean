import Cut.MixRepairEven

/-!
Repair each signed column using disjoint designated rows. The
budget allows one row for parity, then at most two rows per piece
for each of the at most three length columns.
-/

namespace Cut.MixRepair
open Rotation List

variable {path : Bool} {K M : ℤ} {owner : Port → Pot} {pool js : List Port} {e : Edge}
  {k n : ℕ}

private theorem all_flips (h : 10000 ≤ M) (o : Ordinary path K (Good path M) owner pool)
    (w : Edge → ℤ) (le : ∀ e ∈ lengths path, |w e| ≤ (k:ℤ)*(M/100))
    (es : List Edge) (nd : es.Nodup) (sub : es ⊆ lengths path)
    (pairs : Pairs path M pool (es.length*(2*k))) :
    ∃ taken left js, pool.Perm (taken ++ left) ∧ taken.length ≤ es.length*(2*k) ∧
      Added path M owner taken js ∧
      ∀ d ∈ lengths path, err path js d = if d ∈ es then -2*w d else 0 := by
  induction es generalizing pool with
  | nil => exact ⟨[],pool,[],Perm.refl _,by simp,Added.empty ..,by simp [err_empty]⟩
  | cons e es ih =>
    obtain ⟨no,nd⟩ := nodup_cons.mp nd
    rw [length_cons,Nat.succ_mul] at pairs ⊢
    have he := sub (a := e) mem_cons_self
    obtain ⟨u,l,x,p,sz,a,fix⟩ := flip_sum h he o (pairs.weaken (by omega)) (le e he)
    obtain ⟨v,r,y,q,count,b,eq⟩ := ih (o.remaining p) nd
      (fun _ m => sub (mem_cons_of_mem _ m)) (pairs.after p (by omega))
    refine ⟨u ++ v,r,x ++ y,?_,?_,a.append b,?_⟩
    · rw [append_assoc]
      exact p.trans (q.append_left _)
    · rw [length_append]
      omega
    · intro d hd
      rw [err_append,fix d hd,eq d hd]
      by_cases same : d = e
      · subst d
        simp [delta,no]
      · simp [delta,same]

theorem make_zero (h : 10000 ≤ M) (o : Ordinary path K (Good path M) owner pool)
    (pairs : Pairs path M pool (450*js.length))
    (valid : ∀ z ∈ js, Good path M z) (ev : EvenErrors path js) :
    ∃ taken left us, pool.Perm (taken ++ left) ∧ taken.length ≤ 450*js.length ∧
      Added path M owner taken us ∧ ∀ d ∈ lengths path, err path (js ++ us) d = 0 := by
  let w (e : Edge) := err path js e/2
  have cap (e : Edge) (_ : e ∈ lengths path) :
      |w e| ≤ ((75*js.length : ℕ) : ℤ)*(M/100) := by
    have size := error_bound h valid e
    have eq : 150*(js.length:ℤ)*(M/100) = 2*(((75*js.length : ℕ) : ℤ)*(M/100)) := by
      push_cast
      ring
    rw [eq,abs_eq_max_neg] at size
    unfold w
    rw [abs_eq_max_neg]
    omega
  have size : (lengths path).length*(2*(75*js.length)) ≤ 450*js.length := by
    cases path <;> simp [lengths] <;> omega
  have nd : (lengths path).Nodup := by cases path <;> decide
  obtain ⟨u,l,x,p,c,a,eq⟩ := all_flips h o w cap _ nd (Subset.refl _) (pairs.weaken size)
  refine ⟨u,l,x,p,c.trans size,a,?_⟩
  intro d hd
  rw [err_append,eq d hd,if_pos hd]
  have := ev d hd
  unfold w
  omega

def signCost (n : ℕ) := 1+450*(n+6)

theorem signs (h : 10000 ≤ M) (small : 100*K ≤ M)
    (o : Ordinary path K (Good path M) owner pool)
    (choice : OddChoice path M pool) (pairs : Pairs path M pool (signCost js.length))
    (valid : ∀ z ∈ js, Good path M z)
    (eq : EqualCounts path js) (parity : CorrectParity path js) :
    ∃ taken left add, pool.Perm (taken ++ left) ∧ taken.length ≤ signCost js.length ∧
      Added path M owner taken add ∧ Consistent path (js ++ add) := by
  obtain ⟨u,l,x,p,sz,a,even⟩ := make_even h small o choice parity
  have size : u.length+450*(js ++ x).length ≤ signCost js.length := by
    have := a.size
    rw [length_append,signCost]
    omega
  obtain ⟨v,r,y,q,count,b,zero⟩ := make_zero h (o.remaining p) (pairs.after p size)
    (forall_mem_append.mpr ⟨valid,a.good⟩) even
  refine ⟨u ++ v,r,x ++ y,?_,?_,a.append b,?_⟩
  · rw [append_assoc]
    exact p.trans (q.append_left _)
  · rw [length_append]
    omega
  · rw [← append_assoc]
    exact consistent_of_zero ((eq.append a.counts).append b.counts) zero

#print axioms signs

end Cut.MixRepair
