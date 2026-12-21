import Cut.Turn

/-! Indexed lists of all rows we take and put back. -/
namespace Cut.Rotation

open List Point

noncomputable def role (e : Edge) : Equiv.Perm Point :=
  if h : e.1 ≠ e.2 then (reindex h).choose else Equiv.refl Point

theorem role_spec {e : Edge} (h : e.1 ≠ e.2) :
    role e e.1 = p ∧ role e e.2 = q := by
  rw [role,dif_pos h]
  exact (reindex h).choose_spec

abbrev Orders := Edge → List ℤ

noncomputable def turns (s : ℕ) (F : ℕ → Pot) (X : Orders) (e : Edge) (g : Line → Pot) :=
  (range s).map fun i => g (turn F e (X e) i) ∘ role e

noncomputable def outgoing (s : ℕ) (F : ℕ → Pot) (X : Orders) (es : List Edge) :=
  (es.flatMap fun e => turns s F X e Line.first) ++ (range s).map (draft F)

noncomputable def incoming (s : ℕ) (F : ℕ → Pot) (X : Orders) (es : List Edge) :=
  es.flatMap fun e => turns s F X e Line.second

theorem switch_lists {s : ℕ} {es : List Edge} {F : ℕ → Pot} {X : Orders}
    (ho : Oriented es) (h : ∀ e ∈ es, (X e).length = s ∧
      read e (F s) - read e (F 0) = (X e).sum)
    (work : List Edge) (sub : work ⊆ es) (nd : work.Nodup) :
    ∀ e ∈ es, ((outgoing s F X work).map (read e)).Perm
      ((if e ∈ work then X e else ((range s).map (draft F)).map (read e)) ++
        (incoming s F X work).map (read e)) := by
  induction work with
  | nil => simp [outgoing,incoming]
  | cons e work ih =>
    obtain ⟨no,nd⟩ := nodup_cons.mp nd
    have old := ih (fun _ hx => sub (mem_cons_of_mem _ hx)) nd
    have he := sub (mem_cons_self (a := e) (l := work))
    have hn (z : Edge) (hz : z ∈ es) : z.swap ∉ es := ho _ _ hz
    have hne : e.1 ≠ e.2 := by
      intro heq
      have hw : e.swap = e := Prod.ext heq.symm heq
      exact hn e he (hw.symm ▸ he)
    obtain ⟨ha,hb⟩ := role_spec (e := e) hne
    obtain ⟨hp,hq,other⟩ := turn_effect (h e he).1 (h e he).2 (role e) ha hb
    intro d hd
    have ticket := old d hd
    have hA : outgoing s F X (e :: work) = turns s F X e Line.first ++
        outgoing s F X work := by simp [outgoing]
    have hB : incoming s F X (e :: work) = turns s F X e Line.second ++
        incoming s F X work := by simp [incoming]
    rw [hA,hB,map_append,map_append]
    by_cases hde : d = e
    · subst d
      rw [if_neg no] at ticket
      rw [if_pos (mem_cons_self ..),show (turns s F X e Line.first).map (read e) = X e from hp,
        show (turns s F X e Line.second).map (read e) = _ from hq]
      exact ticket.append_left _
    · have hds : d ≠ e.swap := fun eq => hn e he (eq ▸ hd)
      simp only [mem_cons,hde,false_or]
      refine ((other d hde hds).append ticket).trans ?_
      exact perm_append_comm_assoc _ _ _

def Ordered (es : List Edge) (s : ℕ) (K : ℤ) (S : Pot) (X : Orders) :=
  ∀ e ∈ es, (X e).length = s ∧ (X e).sum = read e S ∧
    (∀ x ∈ X e, Within K x) ∧
    ∀ i ≤ s, Within (2*s*K) (s * ((X e).take i).sum - i * read e S)

theorem order_exists {es : List Edge} {s : ℕ} {K : ℤ} {S : Pot} {req : Orders}
    (h : ∀ e ∈ es, (req e).length = s ∧ (req e).sum = read e S ∧
      (∀ x ∈ req e, Within K x)) :
    ∃ X : Orders, Ordered es s K S X ∧ ∀ e ∈ es, (X e).Perm (req e) := by
  have aux (e : Edge) (he : e ∈ es) :=
    balanced_requests (h e he).1 (h e he).2.1 (h e he).2.2
  choose! X hx hb using aux
  refine ⟨X, ?_, hx⟩
  intro e he
  exact ⟨(hx e he).length_eq.trans (h e he).1,(hx e he).sum_eq.trans (h e he).2.1,
    fun x hh => (h e he).2.2 x ((hx e he).mem_iff.mp hh),hb e he⟩

end Cut.Rotation

#print axioms Cut.Rotation.switch_lists
#print axioms Cut.Rotation.order_exists
