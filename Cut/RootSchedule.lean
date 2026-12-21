import Cut.RootRanks

/-!
Run the internal cuts in order of weight, then fill the terminal
suffixes. Counts include every short forest filled during the run.
-/

namespace Cut.Root.Scaffold

open G57 List Rows

variable {V : Type*} [Fintype V] {S : Scaffold V} {R : Rooting V} {a : V → Forest V}
    {s : ℕ} {done later : List (Block V)} {ps : Queue V} {rs xs : Rows V} {ds : List ℕ}

def Ready (S : Scaffold V) (R : Rooting V) (a : V → Forest V) (s : ℕ) :=
  ∃ done rs xs ds, done.Perm S.blocks ∧ S.Prefix R a s done [] rs xs ds ∧
    (book rs xs).length ≤ 12*s

theorem Plan.terminals (b : S.Plan R a s) (pm : (done ++ ps.map Prod.fst).Perm S.blocks)
    (l : Levels (factor*s) (factor*S.rate s) done.length ps)
    (e : S.Prefix R a s done ps rs xs ds)
    (cap : (book rs xs).length+6*ps.length ≤ 12*s) :
    S.Ready R a s := by
  classical
  induction ps generalizing done rs ds with
  | nil => exact ⟨done,rs,xs,ds,by simpa using pm,e,cap⟩
  | cons z ps ih =>
    obtain ⟨w,h⟩ := z
    have le : done.length ≤ S.blocks.length := by
      have := pm.length_eq
      rw [length_append,length_map] at this
      omega
    have hw : w ∈ S.blocks := pm.subset (mem_append_right _ mem_cons_self)
    have hi : 9950*(factor*s) ≤ h := by
      have hl : 9994*(factor*s) ≤ h + 12*((factor*S.rate s)*done.length) := l.1
      rw [Nat.mul_assoc factor] at hl
      have := Nat.mul_le_mul_left factor (S.scale s _ le)
      omega

    rw [length_cons] at cap
    obtain ⟨vs,e',count⟩ := e.terminal hi (b.valid.arc hw) (by omega)
    apply ih (done := w::done) _ l.2 e' (by omega)
    apply Perm.trans _ pm
    rw [map_cons,perm_iff_count]
    intro i
    simp only [count_cons,count_append]
    omega

theorem Plan.schedule (b : S.Plan R a s) (o : S.Order done ps later)
    (ord : Ranked a (ps.map Prod.fst ++ later))
    (l : Levels (factor*s) (factor*S.rate s) done.length ps)
    (e : S.Prefix R a s done ps rs xs ds)
    (cap : (book rs xs).length ≤ 4 + 8*(S.rate s * done.length)) :
    S.Ready R a s := by
  induction later using WellFounded.induction (measure List.length).wf
      generalizing done ps rs xs ds with
  | h later ih =>
    have len := o.many
    have group := o.group
    rcases ps with _ | ⟨⟨w,h⟩,ps⟩
    · simp at len
    rw [length_cons] at len
    have large := b.rate_floor
    have total := b.small
    have hi := o.above l
    have le := o.limit
    have sub := S.scale s _ le
    rcases later with _ | ⟨u,_ | ⟨v,_ | ⟨t,later⟩⟩⟩
    · have pm := o.contents
      rw [append_nil] at pm
      apply b.terminals pm l e
      rw [length_cons]
      rw [Nat.mul_succ] at sub
      omega
    · simp at group
    · simp at group

    have pm := o.contents
    rw [map_cons,cons_append] at pm ord
    have little := b.little pm ord (by simp only [length_append,length_map,length_cons]; omega)
    change weight a w.lows ≤ 4*S.rate s at little
    let g := S.rate s * (done.length + 1)
    have room : (book rs xs).length + 9 + weight a w.lows + 1 ≤ 100*g := by
      unfold g
      rw [Nat.mul_succ]
      omega
    obtain ⟨qs,us,es,ys,k,i,c⟩ :=
      burst u v t (b.valid.arc o.front) (b.ok o.front) e.issued room sub hi e.sized
    have nextState := e.internal hi i k
    have step := o.next k.order
    have ranks := l.push (qs := qs) (by omega) (by
      rw [Nat.mul_assoc]
      exact k.levels)
    refine ih later (show later.length < (u::v::t::later).length by simp; omega) step ?_ ranks nextState ?_
    · rw [map_append,k.order,append_assoc]
      exact (pairwise_cons.mp ord).2
    · rw [c,length_cons,Nat.mul_succ]
      omega

#print axioms Plan.schedule

end Cut.Root.Scaffold
