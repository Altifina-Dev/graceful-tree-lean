import Cut.JoinPackets

/-!
Choose all meetings after the packet boundaries have been fixed.
The records in each list are oriented pairs (outer mark, inner mark).
The order of the list follows the prescribed connection, so a traversal
starting on the inside may use an edge in the opposite direction.
-/

namespace Cut.Join

open List Exchange Packets Transfers

abbrev Meeting := ℕ × ℕ

def getMark (side : Bool) (m : Meeting) := if side then m.2 else m.1

def getPath (side : Bool) (r : Aux × Aux) := if side then r.2 else r.1

def cross (side : Bool) (x y : ℕ) : Meeting := if side then (y,x) else (x,y)

/-- After the rows of the packets, there is either one last meeting
or an additional path from the opening opposite to the current mark. -/
def finalMeetings (side : Bool) (x y : ℕ) : Option Aux → List Meeting
  | none => [cross side x y]
  | some z => [cross side x z.first, cross (!side) z.last y]

/-- At each row, visit the opposite opening first and return via the
other path of that row. -/
def traverse (side : Bool) (y : ℕ) (extra : Option Aux) : ℕ → Packet → List Meeting
  | x, [] => finalMeetings side x y extra
  | x, r :: rs =>
    cross side x (getPath (!side) r).first ::
    cross (!side) (getPath (!side) r).last (getPath side r).first ::
      traverse side y extra (getPath side r).last rs

def meetings (q : Start) (rows : Packet) :=
  traverse q.link.left.inner q.link.right.mark q.extra q.link.left.mark rows

private theorem traverse_proj (side want : Bool) (x y : ℕ) (extra : Option Aux) (rows : Packet) :
    (traverse side y extra x rows).map (getMark want) =
      (if side = want then [x] else []) ++
      (rows.map (getPath want)).flatMap Aux.marks ++
      (if side = want then [] else extra.toList.flatMap Aux.marks) ++
      (if (if extra.isSome then side else !side) = want then [y] else []) := by
  induction rows generalizing x with
  | nil => cases extra <;> cases side <;> cases want <;> rfl
  | cons r rs ih =>
    rw [traverse, map_cons, map_cons, ih]
    cases side <;> cases want <;>
      simp only [getMark, cross, getPath, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, if_true, if_false, map_cons, flatMap_cons, Aux.marks,
        cons_append, nil_append, append_assoc]

theorem meetings_proj {q : Start} (hq : q.ok) (rows : Packet) (side : Bool) :
    ((meetings q rows).map (getMark side)).Perm
      (q.link.marks side ++ (q.used side).flatMap Aux.marks ++
        (rows.map (getPath side)).flatMap Aux.marks) := by
  have he : (if q.extra.isSome then q.link.left.inner else !q.link.left.inner) =
      q.link.right.inner := by
    unfold Start.ok at hq
    cases ex : q.extra with
    | none =>
      rw [ex] at hq
      cases hl : q.link.left.inner <;> cases hr : q.link.right.inner <;>
        simp [hl,hr] at hq ⊢
    | some z =>
      rw [ex] at hq
      exact hq.1
  rw [meetings, traverse_proj, he]
  have hu : (q.used side).flatMap Aux.marks =
      if q.link.left.inner = side then [] else q.extra.toList.flatMap Aux.marks := by
    unfold Start.used
    split <;> rfl
  rw [hu,Link.marks, Incidence.marks, Incidence.marks, perm_iff_count]
  intro n
  simp only [count_append]
  omega

variable {a b j d : ℕ → ℕ} {s t H M : ℕ}

/-- The list of packets in group i. -/
def block (qs : List Packet) (j : ℕ → ℕ) (i : ℕ) := (qs.take (j (i+1))).drop (j i)

def rowsAt (qs : List Packet) (j : ℕ → ℕ) (i : ℕ) := (block qs j i).flatten

theorem block_prefix (qs : List Packet) (plan : Plan a b s t H M j d)
    {i : ℕ} (hi : i ≤ s) : (range i).flatMap (block qs j) = qs.take (j i) := by
  induction i with
  | zero => simp [plan.starts]
  | succ i ih =>
    have hm := plan.room i hi
    rw [range_succ, flatMap_append, flatMap_singleton, ih (by omega), block]
    have h := take_append_drop (j i) (qs.take (j (i+1)))
    rw [take_take, min_eq_left (by omega)] at h
    exact h

theorem block_all {qs : List Packet} (plan : Plan a b s qs.length H M j d) :
    (range s).flatMap (block qs j) = qs := by
  rw [block_prefix qs plan le_rfl, plan.finishes, take_length]

theorem rows_all {qs : List Packet} (plan : Plan a b s qs.length H M j d) :
    (range s).flatMap (rowsAt qs j) = qs.flatten := by
  have h := congrArg List.flatten (block_all plan)
  unfold rowsAt
  simpa only [flatten_eq_flatMap, flatMap_assoc] using h

/-- All meetings, in connection order. -/
def allMeetings (ss : List Start) (qs : List Packet) (j : ℕ → ℕ) :=
  (range ss.length).flatMap (fun i => meetings (item ss i) (rowsAt qs j i))

variable {k K D h : ℕ} {cs : List Link} {xs ys : List Aux} {ss : List Start}
    {qs : List Packet}

private theorem flatten_order {α β : Type} [Inhabited α]
    (l : List α) (f : α → List β) :
    (range l.length).flatMap (fun i => f (item l i)) = l.flatMap f := by
  have hf := indexed_map l id
  rw [map_id] at hf
  simpa only [flatMap_map, id_eq] using congrArg (List.flatMap f) hf

theorem all_projections (prep : Prepared K D h cs xs ys ss qs)
    (plan : Plan a b cs.length qs.length H M j d)
    (side : Bool) :
    ((allMeetings ss qs j).map (getMark side)).Perm
      (available cs (if side then ys else xs) side) := by
  have hlen : ss.length = cs.length := by rw [← prep.links, length_map]
  have haux : (if side then ys else xs).Perm
      (ss.flatMap (Start.used side) ++ qs.flatten.map (getPath side)) := by
    cases side
    · exact prep.outer
    · exact prep.inner
  rw [allMeetings, map_flatMap]
  refine Perm.trans (Perm.flatMap_left _ (fun i hi =>
    meetings_proj (prep.extras _ (item_mem (mem_range.mp hi))) _ side)) ?_
  refine (flatMap_append_perm _ _ _).symm.trans ?_
  refine ((flatMap_append_perm _ _ _).symm.append_right _).trans ?_
  have h₁ := flatten_order ss (fun z => z.link.marks side)
  have h₂ := flatten_order ss (fun z => (z.used side).flatMap Aux.marks)
  have h₃ : (range ss.length).flatMap (fun i =>
      ((rowsAt qs j i).map (getPath side)).flatMap Aux.marks) =
      (qs.flatten.map (getPath side)).flatMap Aux.marks := by
    rw [hlen]
    conv_rhs => rw [← rows_all plan]
    simp only [flatMap_map,flatMap_assoc]
  rw [h₁,h₂,h₃,append_assoc,←flatMap_assoc]
  unfold available
  have he : ss.flatMap (fun z => z.link.marks side) = cs.flatMap (Link.marks side) := by
    rw [← prep.links, flatMap_map]
  rw [he, ← flatMap_append]
  exact (haux.symm.flatMap_right _).append_left _

#print axioms all_projections

theorem mate_exists (inv : Inventory k K D h cs xs ys)
    (prep : Prepared K D h cs xs ys ss qs) (plan : Plan a b cs.length qs.length H M j d) :
    ∃ mate : ℕ → ℕ, ((range (2*k-1)).map mate).Perm (range (2*k-1)) ∧
      ∀ e ∈ allMeetings ss qs j, mate e.1 = e.2 := by
  let ms := allMeetings ss qs j
  have ho : (ms.map Prod.fst).Perm (range (2*k-1)) :=
    (all_projections prep plan false).trans inv.outer
  have hi : (ms.map Prod.snd).Perm (range (2*k-1)) :=
    (all_projections prep plan true).trans inv.inner
  have he : ∀ i, ∃ t : ℕ, ∀ e ∈ ms, e.1 = i → t = e.2 := by
    intro i
    by_cases h : i ∈ ms.map Prod.fst
    · obtain ⟨e,hm,rfl⟩ := mem_map.mp h
      refine ⟨e.2,?_⟩
      intro e' hm' eq
      exact congrArg Prod.snd (inj_on_of_nodup_map (ho.symm.nodup nodup_range) hm hm' eq.symm)
    · exact ⟨0,fun e hm eq => (h (mem_map.mpr ⟨e,hm,eq⟩)).elim⟩
  let mate := fun i => Classical.choose (he i)
  have ready (e) (hm : e ∈ ms) : mate e.1 = e.2 := Classical.choose_spec (he _) _ hm rfl
  refine ⟨mate,?_,ready⟩
  refine (ho.symm.map _).trans (Perm.trans (Perm.of_eq ?_) hi)
  rw [map_map]
  exact map_congr_left ready

theorem plan_bound (plan : Plan a b s t H M j d) {i : ℕ} (hi : i ≤ s) : j i ≤ t := by
  have hm (n : ℕ) (hn : i ≤ n) (hu : n ≤ s) : j i ≤ j n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      have := ih (by omega)
      have := plan.room _ hu
      omega
  rw [← plan.finishes]
  exact hm _ hi le_rfl

private theorem value_prefix (prep : Prepared K D h cs xs ys ss qs) (n : ℕ)
    (hn : n ≤ qs.length) :
    packetValue (qs.take n).flatten = 2 * total (valueAt qs) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (by omega)
    have h : n < qs.length := hn
    have ht : qs.take (n+1) = qs.take n ++ [item qs n] := by
      rw [take_succ, item, getElem?_eq_getElem h]
      rfl
    have he := (prep.pairs (item qs n) (item_mem h)).1.2.2
    rw [ht, flatten_append, flatten_singleton, step]
    unfold valueAt half at ih ⊢
    unfold packetValue at *
    rw [map_append, sum_append]
    omega

theorem block_value (prep : Prepared K D h cs xs ys ss qs)
    (plan : Plan a b s qs.length H M j d) {i : ℕ} (hi : i < s) :
    packetValue (rowsAt qs j i) =
      2 * (total (valueAt qs) (j (i+1)) - total (valueAt qs) (j i)) := by
  have ha := value_prefix prep (j i) (plan_bound plan hi.le)
  have hb := value_prefix prep (j (i+1)) (plan_bound plan hi)
  have ht := take_append_drop (j i) (qs.take (j (i+1)))
  have := plan.room i hi
  rw [take_take, min_eq_left (by omega)] at ht
  rw [← ht, flatten_append] at hb
  unfold rowsAt block
  unfold packetValue at *
  rw [map_append, sum_append] at hb
  omega

def connection (ss : List Start) (qs : List Packet) (j : ℕ → ℕ) (i : ℕ) :=
  meetings (item ss i) (rowsAt qs j i)

theorem selected_in_connection (prep : Prepared K D h cs xs ys ss qs)
    (plan : Plan a b cs.length qs.length H M j d) {i u : ℕ} (hi : i < cs.length) (hu : u < M) :
    let m := (connection ss qs j i).map Prod.fst
    names qs (j i + u) ∈ m ∧ names qs (qs.length + (j i + u)) ∈ m := by
  have hm := plan.room i hi
  have hmax : j (i+1) ≤ qs.length := plan_bound plan hi
  have hq : j i + u < qs.length := by omega
  have e : item qs (j i + u) ∈ block qs j i := by
    unfold block
    apply mem_iff_getElem.mpr
    have hlt : u < ((qs.take (j (i+1))).drop (j i)).length := by
      rw [length_drop, length_take]
      omega
    exact ⟨u,hlt,by rw [getElem_drop, getElem_take, item, getElem?_eq_getElem hq]; rfl⟩
  have hmem : rowAux (item qs (j i + u)) ∈ (rowsAt qs j i).map Prod.fst := by
    apply mem_map.mpr
    refine ⟨_,mem_flatten.mpr ⟨_,e,?_⟩,rfl⟩
    exact item_mem (prep.pairs _ (item_mem hq)).1.1
  have hi' : i < ss.length := by rwa [← prep.links,length_map] at hi
  have hp := meetings_proj (prep.extras _ (item_mem hi')) (rowsAt qs j i) false
  have hsub : (rowAux (item qs (j i + u))).marks ⊆ (connection ss qs j i).map Prod.fst := by
    intro x hx
    exact hp.symm.subset (mem_append_right _ (mem_flatMap.mpr ⟨_,hmem,hx⟩))
  dsimp only
  rw [names, if_pos hq, names, if_neg (by omega), Nat.add_sub_cancel_left]
  exact ⟨hsub (by simp [Aux.marks]), hsub (by simp [Aux.marks])⟩

#print axioms mate_exists
#print axioms block_value
#print axioms selected_in_connection

def outerMarks (ss : List Start) (qs : List Packet) (j : ℕ → ℕ) (i : ℕ) :=
  (connection ss qs j i).map Prod.fst

def picked (qs : List Packet) (M start : ℕ) :=
  (range M).map (fun u => names qs (start + u)) ++
  (range M).map (fun u => names qs (qs.length + (start + u)))

theorem outer_perm (inv : Inventory k K D h cs xs ys)
    (prep : Prepared K D h cs xs ys ss qs) (plan : Plan a b cs.length qs.length H M j d) :
    ((range cs.length).flatMap (outerMarks ss qs j)).Perm (range (2*k-1)) := by
  have ho : ((allMeetings ss qs j).map Prod.fst).Perm (range (2*k-1)) :=
    (all_projections prep plan false).trans inv.outer
  have hl : ss.length = cs.length := by rw [← prep.links,length_map]
  rw [allMeetings,hl,map_flatMap] at ho
  exact ho

private theorem picked_nodup (inv : Inventory k K D h cs xs ys)
    (prep : Prepared K D h cs xs ys ss qs)
    {n : ℕ} (hn : n + M ≤ qs.length) : (picked qs M n).Nodup := by
  let l := (range M).map (n + ·) ++ (range M).map (fun u => qs.length + (n + u))
  have sub : l ⊆ range (2 * qs.length) := by
    intro x hx
    rcases mem_append.mp hx with hm | hm <;>
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hm <;> rw [mem_range] at hu ⊢ <;> omega
  have distinct : l.Nodup := by
    refine nodup_append.mpr ⟨nodup_range.map (fun _ _ h => Nat.add_left_cancel h),
      nodup_range.map (fun _ _ h => Nat.add_left_cancel (Nat.add_left_cancel h)), ?_⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    rw [mem_range] at hu
    omega
  have hp : (l.map (names qs)).Nodup := distinct.map_on (fun _ hx _ hy =>
    inj_on_of_nodup_map (prep.named inv).nodup (sub hx) (sub hy))
  simpa only [l, map_append, map_map, Function.comp_def] using hp

private theorem remove_picked (inv : Inventory k K D h cs xs ys)
    (prep : Prepared K D h cs xs ys ss qs) (plan : Plan a b cs.length qs.length H M j d)
    {i : ℕ} (hi : i < cs.length) :
    ∃ rest, (outerMarks ss qs j i).Perm (picked qs M (j i) ++ rest) ∧
      ∀ z ∈ rest, z < 2*k-1 ∧ ¬Selected cs.length qs.length M j (names qs) z := by
  have hp := outer_perm inv prep plan
  have hd := hp.symm.nodup nodup_range
  have hx : (picked qs M (j i)).Nodup :=
    picked_nodup inv prep ((plan.room _ hi).trans (plan_bound plan hi))
  have sub : picked qs M (j i) ⊆ outerMarks ss qs j i := by
    intro x h
    rcases mem_append.mp h with hm | hm
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hm
      exact (selected_in_connection prep plan hi (mem_range.mp hu)).1
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hm
      exact (selected_in_connection prep plan hi (mem_range.mp hu)).2
  obtain ⟨l,hl,hs⟩ := subperm_of_subset hx sub
  obtain ⟨rest,hr⟩ := hs.exists_perm_append
  have hperm := hr.trans (hl.append_right rest)
  refine ⟨rest,hperm,?_⟩
  intro z hz
  have here := hperm.symm.subset (mem_append_right _ hz)
  have hi' := mem_range.mpr hi
  refine ⟨mem_range.mp (hp.subset (mem_flatMap.mpr ⟨_,hi',here⟩)), ?_⟩
  rintro ⟨u,w,hu,hw,h⟩
  have there : z ∈ outerMarks ss qs j u := by
    obtain ⟨ha,hb⟩ := selected_in_connection prep plan hu hw
    rcases h with rfl | rfl <;> assumption
  obtain ⟨hn,hpw⟩ := nodup_flatMap.mp hd
  have dis (x y : ℕ) (hx : x < cs.length) (hy : y < cs.length) (hxy : x < y) :
      (outerMarks ss qs j x).Disjoint (outerMarks ss qs j y) := by
    have h' := pairwise_iff_getElem.mp hpw x y (by simpa) (by simpa) hxy
    rw [getElem_range,getElem_range] at h'
    exact h'
  rcases lt_trichotomy i u with hlt | rfl | hgt
  · exact disjoint_left.mp (dis i u hi hu hlt) here there
  · have hm : z ∈ picked qs M (j i) := by
      rcases h with h | h
      · exact mem_append_left _ (mem_map.mpr ⟨_,mem_range.mpr hw,h.symm⟩)
      · exact mem_append_right _ (mem_map.mpr ⟨_,mem_range.mpr hw,h.symm⟩)
    exact (nodup_append.mp (hperm.nodup (hn _ hi'))).2.2 z hm z hz rfl
  · exact disjoint_left.mp (dis u i hu hi hgt) there here

/-- Every outer mark of this connection is charged at its actual gain.
The base and packet values already charge 2P per outer mark, so the
identity puts exactly that term back on the target side. -/
theorem exact_connection {P : ℕ} {len : ℕ → ℕ}
    (inv : Inventory k K D h cs xs ys) (prep : Prepared K D h cs xs ys ss qs)
    (plan : Plan (needAt ss) (valueAt qs) cs.length qs.length H M j d)
    (adj : Adjusted (2*k-1) P cs.length qs.length M (needAt ss) (valueAt qs) j (names qs) len)
    {i : ℕ} (hi : i < cs.length) :
    let c := item ss i
    let om := outerMarks ss qs j i
    c.base + packetValue (rowsAt qs j i) + (om.map len).sum =
      c.link.target + om.length * (2 * P) := by
  dsimp only
  obtain ⟨rest,hp,hr⟩ := remove_picked inv prep plan hi
  have hrest : (rest.map len).sum = rest.length * (2 * P) := by
    have he : rest.map len = rest.map (Function.const ℕ (2 * P)) := by
      exact map_congr_left (fun z hz => adj.fixed _ (hr z hz).1 (hr z hz).2)
    rw [he,map_const,sum_replicate]
    simp
  have hc := adj.exact_length i hi
  have ht := prep.needs _ (item_mem (l := ss) (i := i) (by rwa [← prep.links,length_map] at hi))
  rw [total_map (fun u => len _ + len _), sum_map_add] at hc
  rw [needAt] at hc
  rw [block_value prep plan hi, (hp.map len).sum_eq, hp.length_eq, length_append,
    map_append, sum_append,hrest,picked,map_append,sum_append,length_append,length_map,length_map,
    length_range, map_map,map_map]
  rw [show (M + M + rest.length) * (2 * P) = M * (4 * P) + rest.length * (2 * P) by ring]
  simp only [Function.comp_def]
  omega

#print axioms exact_connection

end Cut.Join
