import Cut.JoinBridges

/-!
Each connecting chain alternates between the openings. The ordered
list of auxiliary paths records the opening containing each one.
An itinerary starts and ends at marks and includes both end meetings.
-/

namespace Cut.Join

open List Exchange Packets

abbrev Stop := Bool × Aux

def tagged (s : Bool) (xs : List Aux) : List Stop := xs.map (s, ·)

def stopPath (s : Bool) (r : Aux × Aux) : Stop := (s,getPath s r)

def stops (s : Bool) (extra : Option Aux) : Packet → List Stop
  | [] => tagged (!s) extra.toList
  | r :: rs => stopPath (!s) r :: stopPath s r :: stops s extra rs

def visits (q : Start) (rs : Packet) := stops q.link.left.inner q.extra rs

inductive Itinerary : Bool → ℕ → Bool → ℕ → List Meeting → List Stop → Prop
  | direct (s : Bool) (x y : ℕ) : Itinerary s x (!s) y [cross s x y] []
  | next {s t : Bool} (x : ℕ) (z : Aux) {y : ℕ} {ms : List Meeting} {zs : List Stop} :
    Itinerary (!s) z.last t y ms zs →
    Itinerary s x t y (cross s x z.first :: ms) ((!s,z) :: zs)

theorem itinerary (q : Start) (hq : q.ok) (rs : Packet) :
    Itinerary q.link.left.inner q.link.left.mark q.link.right.inner q.link.right.mark
      (meetings q rs) (visits q rs) := by
  unfold meetings visits
  generalize q.link.left.mark = x
  induction rs generalizing x with
  | nil =>
    rw [traverse,stops]
    unfold Start.ok at hq
    cases ex : q.extra with
    | none =>
      rw [ex] at hq
      have h : q.link.right.inner = !q.link.left.inner := by
        cases h₁ : q.link.left.inner <;> cases h₂ : q.link.right.inner <;>
          simp [h₁,h₂] at hq ⊢
      rw [h]
      exact .direct ..
    | some z =>
      rw [ex] at hq
      have h := hq.1
      rw [← h]
      apply Itinerary.next x z
      simpa only [Bool.not_not] using Itinerary.direct (!q.link.left.inner) z.last
        q.link.right.mark
  | cons r rs ih =>
    rw [traverse,stops]
    apply Itinerary.next
    have h := Itinerary.next (s := !q.link.left.inner)
      (getPath (!q.link.left.inner) r).last (getPath q.link.left.inner r)
      (by rw [Bool.not_not]; exact ih _)
    rw [Bool.not_not] at h
    exact h

theorem visits_perm (q : Start) (rs : Packet) :
    (visits q rs).Perm
      (tagged false (q.used false) ++ tagged false (rs.map Prod.fst) ++
       (tagged true (q.used true) ++ tagged true (rs.map Prod.snd))) := by
  unfold visits
  induction rs with
  | nil => cases h : q.link.left.inner <;> simp [stops,tagged,Start.used,h]
  | cons r rs ih =>
    rw [stops]
    refine ((ih.cons _).cons _).trans ?_
    cases h : q.link.left.inner <;> rw [perm_iff_count] <;> intro i <;>
      simp only [stopPath,getPath,tagged,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        if_true,if_false,map_cons,count_cons,count_append] <;> omega

theorem visits_value (q : Start) (rs : Packet) :
    ((visits q rs).map (fun z => z.2.value)).sum =
      (q.extra.toList.map Aux.value).sum + packetValue rs := by
  unfold visits
  induction rs with
  | nil => simp [stops,tagged,packetValue,Function.comp_def]
  | cons r rs ih =>
    rw [stops,map_cons,map_cons,sum_cons,sum_cons,ih]
    simp only [packetValue,map_cons,sum_cons,pairValue]
    cases q.link.left.inner <;> simp [stopPath,getPath] <;> omega

def journey (ss : List Start) (qs : List Packet) (j : ℕ → ℕ) (i : ℕ) :=
  visits (item ss i) (rowsAt qs j i)

variable {a b d j : ℕ → ℕ} {H M K D h : ℕ}
    {cs : List Link} {xs ys : List Aux} {ss : List Start} {qs : List Packet}

private theorem visits_side (s : Bool) (plan : Plan a b ss.length qs.length H M j d) :
    ((range ss.length).flatMap (fun i => tagged s ((item ss i).used s) ++
      tagged s ((rowsAt qs j i).map (getPath s)))).Perm
    (tagged s (ss.flatMap (Start.used s) ++ qs.flatten.map (getPath s))) := by
  refine (flatMap_append_perm _ _ _).symm.trans (Perm.of_eq ?_)
  have hf := indexed_map ss id
  rw [map_id] at hf
  have he := congrArg (List.flatMap (Start.used s)) hf
  simp only [flatMap_map,id_eq] at he
  rw [tagged,map_append,he.symm,← rows_all plan]
  simp only [tagged,map_flatMap]

theorem visits_all (prep : Prepared K D h cs xs ys ss qs)
    (plan : Plan a b ss.length qs.length H M j d) :
    ((range ss.length).flatMap (journey ss qs j)).Perm (tagged false xs ++ tagged true ys) := by
  refine (Perm.flatMap_left _ (fun i _ => visits_perm (item ss i) (rowsAt qs j i))).trans ?_
  refine (flatMap_append_perm _ _ _).symm.trans ?_
  exact ((visits_side false plan).trans (prep.outer.symm.map _)).append
    ((visits_side true plan).trans (prep.inner.symm.map _))

#print axioms itinerary
#print axioms visits_all

end Cut.Join
