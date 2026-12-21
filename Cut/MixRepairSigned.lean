import Cut.MixRepairContract

/-!
Repair arbitrary signed terminals of bounded depth once their
column sums form a row. The count used in the simultaneous tests
depends only on the initial budget, even though the final number
of central terminals is not known at selection time.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

def Consistent (path : Bool) (js : List Port) :=
  ∃ (s : ℕ) (S : Pot), Balanced path (fun e => extract e js) s S

variable {path : Bool} {K M : ℤ} {s d n : ℕ} {S : Pot} {legal : Port → Prop}
  {owner : Port → Pot} {pool js small intact : List Port} {fs gs : List Pot}

theorem extract_size (e : Edge) (js : List Port) : (extract e js).length ≤ js.length := by
  rw [extract,length_map]
  exact length_filter_le _ _

theorem Consistent.remove (h : Consistent path js)
    (p : (js ++ contents path fs).Perm (contents path gs ++ small)) :
    Consistent path small := by
  obtain ⟨s,S,q⟩ := h
  refine ⟨s+fs.length-gs.length,fun a => S a+totals fs a-totals gs a,?_⟩
  intro e he
  have col := extract_perm p e
  rw [extract_append,extract_append] at col
  have split := ((extract_contents fs he).symm.append_left _).trans
    (col.trans ((extract_contents gs he).append_right _))
  have sz := split.length_eq
  have sums := split.sum_eq
  rw [length_append,length_append,length_map,length_map,(q _ he).1] at sz
  rw [sum_append,sum_append,(q _ he).2,← read_totals,← read_totals] at sums
  simp only [Rotation.read,Rotation.col] at sums ⊢
  omega

theorem signed_tags (hk : 10 ≤ K)
    (bound : ∀ z ∈ js, legal z ∧ Reach K d z.2)
    (role : ∀ z, legal z → z.1 ∈ edges path) (bal : Consistent path js)
    (o : Ordinary path K legal owner pool)
    (enough : cost d * js.length ≤ n)
    (choices : Choices path K legal pool n)
    (rich : Rich (6*n+3) K (edges path) (fun e x => (e,x) ∈ intact)) :
    ∃ out : List Pot, (contents path out).Perm
      ((js ++ contents path (pool.map owner)) ++ contents path (packets path K intact)) := by
  obtain ⟨used,left,term,done,p,sz,perm,sm⟩ :=
    contract (by omega : 0 ≤ K) legal owner js bound pool o (choices.weaken enough)
  obtain ⟨r,U,h⟩ := bal.remove perm
  have first : (Point.q,Point.p) ∈ edges path := by cases path <;> decide
  have cap := (h _ first).1.symm.trans_le (extract_size _ term)
  obtain ⟨new,finished⟩ := terminal_tags hk (rich_weaken rich (s := 6*r+3) (by omega))
    (fun z hz => role z (sm z hz).1) h (fun z hz => (sm z hz).2)
  refine ⟨(done ++ left.map owner) ++ new,?_⟩
  rw [contents_append,contents_append]
  have cut := (p.map owner).flatMap_right (ports path)
  rw [map_append,flatMap_append] at cut
  have clean : (js ++ contents path (pool.map owner)).Perm
      ((contents path done ++ contents path (left.map owner)) ++ term) := by
    refine (cut.append_left js).trans ?_
    rw [← append_assoc]
    refine (perm.append_right _).trans ?_
    rw [append_assoc,append_assoc]
    exact perm_append_comm.append_left _
  refine (finished.append_left _).trans ?_
  rw [← append_assoc]
  exact clean.symm.append_right _

theorem signed_repair (hk : 10 ≤ K)
    (bound : ∀ z ∈ js, legal z ∧ Reach K d z.2)
    (role : ∀ z, legal z → z.1 ∈ edges path) (bal : Consistent path js)
    (o : Ordinary path K legal owner pool)
    (enough : cost d * js.length ≤ n)
    (choices : Choices path K legal pool n)
    (rich : Rich (6*n+3) K (edges path) (fun e x => (e,x) ∈ intact)) (M : ℤ) :
    ∃ out : List Row, (inventory path out).Perm
      ((js.map (actual path M) ++ inventory path ((pool.map owner).map (realize path M))) ++
        inventory path ((packets path K intact).map (realize path M))) := by
  obtain ⟨out,h⟩ := signed_tags hk bound role bal o enough choices rich
  have p := h.map (actual path M)
  rw [map_append,map_append,actual_contents,actual_contents,actual_contents] at p
  exact ⟨_,p⟩

#print axioms signed_repair

end Cut.MixRepair
