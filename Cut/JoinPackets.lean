import Cut.JoinScale

/-!
Form the packets of Section 8. The flag false is outer and true is inner.
Each value includes the uniform pass credit and one join per inner mark,
before any transfers. Each mark is a local index in the block of p marks.
-/

namespace Cut.Join

open List Exchange Packets Transfers

structure Incidence where
  inner : Bool
  mark : ℕ
  value : ℕ
  deriving Inhabited, DecidableEq

structure Aux where
  first : ℕ
  last : ℕ
  value : ℕ
  deriving Inhabited, DecidableEq

structure Link where
  left : Incidence
  right : Incidence
  target : ℕ
  deriving Inhabited, DecidableEq

structure Start where
  link : Link
  extra : Option Aux
  deriving Inhabited, DecidableEq

def Incidence.marks (side : Bool) (x : Incidence) :=
  if x.inner = side then [x.mark] else []

def Link.marks (side : Bool) (c : Link) := c.left.marks side ++ c.right.marks side

def Link.base (c : Link) := c.left.value + c.right.value

def Aux.marks (q : Aux) := [q.first, q.last]

def Aux.even (q : Aux) := decide (q.value % 2 = 0)

def Start.used (side : Bool) (s : Start) :=
  if s.link.left.inner = side then [] else s.extra.toList

def Start.ok (s : Start) : Prop :=
  match s.extra with
  | none => s.link.left.inner ≠ s.link.right.inner
  | some q => s.link.left.inner = s.link.right.inner ∧ q.value % 2 = 0

def Start.base (s : Start) := s.link.base + (s.extra.toList.map Aux.value).sum

def Start.need (s : Start) := (s.link.target - s.base) / 2

def mass (xs : List Aux) := (xs.map Aux.value).sum

theorem mass_append (xs ys : List Aux) : mass (xs ++ ys) = mass xs + mass ys := by
  rw [mass, map_append, sum_append]
  rfl

theorem mass_perm {xs ys : List Aux} (h : xs.Perm ys) : mass xs = mass ys :=
  (h.map _).sum_nat

theorem aux_count (xs : List Aux) : (xs.flatMap Aux.marks).length = 2 * xs.length := by
  induction xs <;> simp [Aux.marks, Nat.mul_succ, *] at *

theorem link_count (cs : List Link) (side : Bool) :
    (cs.flatMap (Link.marks side)).length ≤ 2 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [flatMap_cons, length_append, length_cons]
    rw [Link.marks, Incidence.marks, Incidence.marks]
    split <;> split <;> simp only [length_append, length_cons, length_nil] <;> omega

/-- Assign the one required opposite-opening path to each connection
whose two incidences are in the same opening. -/
theorem extras (cs : List Link) (xs ys : List Aux)
    (hx : cs.length ≤ (xs.filter Aux.even).length)
    (hy : cs.length ≤ (ys.filter Aux.even).length) :
    ∃ (ss : List Start) (rx ry : List Aux), ss.map Start.link = cs ∧ (∀ q ∈ ss, q.ok) ∧
      xs.Perm (ss.flatMap (Start.used false) ++ rx) ∧
      ys.Perm (ss.flatMap (Start.used true) ++ ry) := by
  induction cs generalizing xs ys with
  | nil => exact ⟨[],xs,ys,rfl,by simp,Perm.rfl,Perm.rfl⟩
  | cons c cs ih =>
    rw [length_cons] at hx hy
    by_cases h : c.left.inner = c.right.inner
    · cases e : c.left.inner with
      | false =>
        obtain ⟨q,hq⟩ := exists_mem_of_length_pos (lt_of_lt_of_le (by omega) hy)
        obtain ⟨hq,he⟩ := mem_filter.mp hq
        have hp := perm_cons_erase hq
        have hl := (hp.filter Aux.even).length_eq
        rw [filter_cons_of_pos he, length_cons] at hl
        obtain ⟨ss,rx,ry,eq,hss,hxs,hys⟩ := ih xs (ys.erase q) (by omega) (by omega)
        refine ⟨⟨c,some q⟩ :: ss,rx,ry,by simp [eq],forall_mem_cons.mpr ⟨?_,hss⟩,?_,?_⟩
        · exact ⟨h,of_decide_eq_true he⟩
        · simpa [Start.used,e] using hxs
        · simpa [Start.used,e] using hp.trans (hys.cons q)
      | true =>
        obtain ⟨q,hq⟩ := exists_mem_of_length_pos (lt_of_lt_of_le (by omega) hx)
        obtain ⟨hq,he⟩ := mem_filter.mp hq
        have hp := perm_cons_erase hq
        have hl := (hp.filter Aux.even).length_eq
        rw [filter_cons_of_pos he, length_cons] at hl
        obtain ⟨ss,rx,ry,eq,hss,hxs,hys⟩ := ih (xs.erase q) ys (by omega) (by omega)
        refine ⟨⟨c,some q⟩ :: ss,rx,ry,by simp [eq],forall_mem_cons.mpr ⟨?_,hss⟩,?_,?_⟩
        · exact ⟨h,of_decide_eq_true he⟩
        · simpa [Start.used,e] using hp.trans (hxs.cons q)
        · simpa [Start.used,e] using hys
    · obtain ⟨ss,rx,ry,eq,hss,hxs,hys⟩ := ih xs ys (by omega) (by omega)
      refine ⟨⟨c,none⟩ :: ss,rx,ry,by simp [eq],forall_mem_cons.mpr ⟨h,hss⟩,?_,?_⟩
      · simpa [Start.used] using hxs
      · simpa [Start.used] using hys

private theorem equal_tips (ss : List Start) (h : ∀ q ∈ ss, q.ok) :
    ((ss.map Start.link).flatMap (Link.marks false)).length +
      2 * (ss.flatMap (Start.used false)).length =
    ((ss.map Start.link).flatMap (Link.marks true)).length +
      2 * (ss.flatMap (Start.used true)).length := by
  induction ss with
  | nil => rfl
  | cons q ss ih =>
    obtain ⟨hq, ht⟩ := forall_mem_cons.mp h
    specialize ih ht
    have hc : (q.link.marks false).length + 2 * (q.used false).length =
        (q.link.marks true).length + 2 * (q.used true).length := by
      rcases q with ⟨c,extra⟩
      cases extra <;> cases e : c.left.inner <;> cases f : c.right.inner <;>
        simp [Start.ok, Start.used, Link.marks, Incidence.marks, e, f] at hq ⊢
    simp only [map_cons, flatMap_cons, length_append]
    omega

private theorem extra_mass (ss : List Start) :
    (ss.map Start.base).sum = ((ss.map Start.link).map Link.base).sum +
      mass (ss.flatMap (Start.used false)) + mass (ss.flatMap (Start.used true)) := by
  induction ss with
  | nil => rfl
  | cons q ss ih =>
    rw [map_cons, sum_cons, map_cons, map_cons, sum_cons, flatMap_cons, flatMap_cons,
      mass_append, mass_append, ih, Start.base]
    cases h : q.link.left.inner <;> simp only [Start.used, h, Bool.false_eq_true,
      Bool.true_eq_false, if_false, if_true, mass, map_nil, sum_nil] <;> omega

/-- The order on the two paths of a row will be chosen later. -/
abbrev Packet := List (Aux × Aux)

def pairValue (r : Aux × Aux) := r.1.value + r.2.value

def packetValue (q : Packet) := (q.map pairValue).sum

def proper (q : Packet) : Prop :=
  1 ≤ q.length ∧ q.length ≤ 2 ∧ packetValue q % 2 = 0

private theorem all_even (z : Packet) (h : ∀ r ∈ z, pairValue r % 2 = 0) :
    packetValue z % 2 = 0 := by
  induction z with
  | nil => rfl
  | cons r z ih =>
    obtain ⟨hr, hz⟩ := forall_mem_cons.mp h
    specialize ih hz
    unfold packetValue at *
    rw [map_cons, sum_cons]
    omega

/-- An odd row can always be paired with another odd row of the remainder. -/
theorem gather (rows : Packet) (h : packetValue rows % 2 = 0) :
    ∃ qs : List Packet, qs.flatten.Perm rows ∧ ∀ q ∈ qs, proper q := by
  match rows with
  | [] => exact ⟨[],Perm.rfl,by simp⟩
  | r :: rs =>
    have hv : packetValue (r :: rs) = pairValue r + packetValue rs := rfl
    by_cases e : pairValue r % 2 = 0
    · obtain ⟨qs,perm,ok⟩ := gather rs (by omega)
      refine ⟨[r] :: qs, perm.cons r, forall_mem_cons.mpr ⟨?_,ok⟩⟩
      simpa [proper, packetValue] using e
    · have h' : ∃ u ∈ rs, pairValue u % 2 ≠ 0 := by
        by_contra hn
        have := all_even rs (fun u hu => by
          by_contra he
          exact hn ⟨u,hu,he⟩)
        omega
      obtain ⟨u,hu,he⟩ := h'
      have hp := perm_cons_erase hu
      have hh : packetValue rs = pairValue u + packetValue (rs.erase u) :=
        (hp.map pairValue).sum_nat
      obtain ⟨qs,perm,ok⟩ := gather (rs.erase u) (by omega)
      refine ⟨[r,u] :: qs, ((perm.cons u).trans hp.symm).cons r,
        forall_mem_cons.mpr ⟨?_,ok⟩⟩
      simp only [proper, packetValue, length_cons, length_nil, map_cons, sum_cons, map_nil, sum_nil]
      omega
termination_by rows.length
decreasing_by
  · simp
  · rw [length_erase_of_mem hu, length_cons]; omega

#print axioms extras
#print axioms gather

def available (cs : List Link) (qs : List Aux) (side : Bool) :=
  cs.flatMap (Link.marks side) ++ qs.flatMap Aux.marks

/-- Bookkeeping supplied by the two openings after crediting each marked
end. The parity condition compares the unadjusted incidences with the
required length of their connection. -/
structure Inventory (k K D h : ℕ) (cs : List Link) (xs ys : List Aux) : Prop where
  outer : (available cs xs false).Perm (range (2*k-1))
  inner : (available cs ys true).Perm (range (2*k-1))
  evenOuter : ∀ x ∈ xs, x.value % 2 = 0
  exceptions : 2 * (ys.filter (fun y => !y.even)).length < k
  long : ∀ c ∈ cs, K*h ≤ c.target
  parity : ∀ c ∈ cs, c.target % 2 = c.base % 2
  incidences : ∀ c ∈ cs, c.base ≤ 2 * (D*h + (D*h+2))
  paths : ∀ x ∈ xs ++ ys, 0 < x.value ∧ x.value ≤ D*h + 2 * (D*h+2)
  total : (cs.map Link.target).sum = (cs.map Link.base).sum + mass xs + mass ys

def half (q : Packet) := packetValue q / 2

/-- A packet contains one or two outer/inner pairs. Its value is even. -/
structure Prepared (K D h : ℕ) (cs : List Link) (xs ys : List Aux)
    (ss : List Start) (qs : List Packet) : Prop where
  links : ss.map Start.link = cs
  extras : ∀ q ∈ ss, q.ok
  outer : xs.Perm (ss.flatMap (Start.used false) ++ qs.flatten.map Prod.fst)
  inner : ys.Perm (ss.flatMap (Start.used true) ++ qs.flatten.map Prod.snd)
  needs : ∀ q ∈ ss, q.link.target = q.base + 2 * q.need ∧
    q.base ≤ weight D * h ∧ K*h ≤ weight D * h + 2 * q.need
  pairs : ∀ q ∈ qs, proper q ∧ 0 < half q ∧ half q ≤ weight D * h
  balance : (ss.map Start.need).sum = (qs.map half).sum

variable {k K D h : ℕ} {cs : List Link} {xs ys : List Aux} {ss : List Start}

private theorem remaining_count (inv : Inventory k K D h cs xs ys)
    (sparse : 8 * cs.length ≤ k) :
    cs.length ≤ (xs.filter Aux.even).length ∧ cs.length ≤ (ys.filter Aux.even).length := by
  have ha := inv.outer.length_eq
  have hb := inv.inner.length_eq
  rw [available, length_append, aux_count, length_range] at ha hb
  have ho : xs.filter Aux.even = xs := filter_eq_self.mpr fun x hx =>
    decide_eq_true (inv.evenOuter _ hx)
  have hc := (filter_append_perm Aux.even ys).length_eq
  rw [length_append] at hc
  rw [ho]
  have := link_count cs false
  have := link_count cs true
  have := inv.exceptions
  omega

private theorem need_spec (inv : Inventory k K D h cs xs ys)
    (hh : 0 < h) (hk : weight D ≤ K) (links : ss.map Start.link = cs)
    (valid : ∀ q ∈ ss, q.ok) {rx ry : List Aux}
    (ho : xs.Perm (ss.flatMap (Start.used false) ++ rx))
    (hi : ys.Perm (ss.flatMap (Start.used true) ++ ry)) :
    ∀ q ∈ ss, q.link.target = q.base + 2 * q.need ∧
      q.base ≤ weight D * h ∧ K*h ≤ weight D * h + 2 * q.need := by
  intro q hq
  have hm : q.link ∈ cs := links ▸ mem_map.mpr ⟨q,hq,rfl⟩
  have hp := inv.parity _ hm
  have hb := inv.incidences _ hm
  have ht := inv.long _ hm
  have he := valid q hq
  have extra : ∀ x ∈ q.extra.toList, x ∈ xs ++ ys := by
    intro x hx
    cases e : q.link.left.inner with
    | false =>
      apply mem_append_right
      exact hi.symm.subset (mem_append_left _ (mem_flatMap.mpr
        ⟨q,hq,by simpa [Start.used,e] using hx⟩))
    | true =>
      apply mem_append_left
      exact ho.symm.subset (mem_append_left _ (mem_flatMap.mpr
        ⟨q,hq,by simpa [Start.used,e] using hx⟩))
  have small : q.base ≤ weight D * h ∧ q.base % 2 = q.link.base % 2 := by
    unfold Start.base
    cases e : q.extra with
    | none =>
      simp only [Option.toList_none, map_nil, sum_nil, Nat.add_zero]
      exact ⟨credit_bound hh (by omega),trivial⟩
    | some x =>
      have hx := (inv.paths x (extra _ (by simp [e]))).2
      rw [Start.ok, e] at he
      simp only [Option.toList_some, map_cons, map_nil, sum_cons, sum_nil, Nat.add_zero]
      exact ⟨credit_bound hh (by omega),by omega⟩
  have := Nat.mul_le_mul_right h hk
  unfold Start.need
  omega

private theorem group_mass (rows : Packet) :
    packetValue rows = mass (rows.map Prod.fst) + mass (rows.map Prod.snd) := by
  simp only [packetValue, mass, map_map, Function.comp_def]
  exact sum_map_add (l := rows) (f := fun x => x.1.value) (g := fun x => x.2.value)

private theorem requirements (ss : List Start)
    (ok : ∀ q ∈ ss, q.link.target = q.base + 2 * q.need) :
    ((ss.map Start.link).map Link.target).sum =
      (ss.map Start.base).sum + 2 * (ss.map Start.need).sum := by
  induction ss with
  | nil => rfl
  | cons q ss ih =>
    obtain ⟨hq,hok⟩ := forall_mem_cons.mp ok
    specialize ih hok
    simp only [map_cons, sum_cons]
    omega

private theorem packet_balance (qs : List Packet) (ok : ∀ q ∈ qs, proper q) :
    packetValue qs.flatten = 2 * (qs.map half).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,hok⟩ := forall_mem_cons.mp ok
    specialize ih hok
    have := hq.2.2
    rw [flatten_cons, map_cons, sum_cons, half]
    unfold packetValue at *
    rw [map_append, sum_append]
    omega

private theorem packet_bound (inv : Inventory k K D h cs xs ys) (hh : 0 < h)
    {q : Packet} (hq : proper q)
    (hu : ∀ row ∈ q, row.1 ∈ xs ∧ row.2 ∈ ys) :
    0 < half q ∧ half q ≤ weight D * h := by
  have hb (r) (hr : r ∈ q) :
      2 ≤ pairValue r ∧ pairValue r ≤ 2 * (D*h + 2 * (D*h+2)) := by
    obtain ⟨hx,hy⟩ := hu r hr
    have := inv.paths _ (mem_append_left _ hx)
    have := inv.paths _ (mem_append_right _ hy)
    unfold pairValue
    omega
  have small : 2 ≤ packetValue q ∧ packetValue q ≤ 4 * (D*h) + 8 * (D*h+2) := by
    obtain ⟨lo,hi,_⟩ := hq
    match q with
    | [] => contradiction
    | [a] =>
      have := hb a (by simp)
      simp only [packetValue, map_cons, map_nil, sum_cons, sum_nil]
      omega
    | [a,b] =>
      have := hb a (by simp)
      have := hb b (by simp)
      simp only [packetValue, map_cons, map_nil, sum_cons, sum_nil]
      omega
    | _ :: _ :: _ :: _ => simp at hi
  have := credit_bound hh small.2
  unfold half
  omega

theorem prepare (inv : Inventory k K D h cs xs ys) (hh : 0 < h) (hk : weight D ≤ K)
    (sparse : 8 * cs.length ≤ k) :
    ∃ ss qs, Prepared K D h cs xs ys ss qs := by
  obtain ⟨hm,hn⟩ := remaining_count inv sparse
  obtain ⟨ss,rx,ry,links,valid,ho,hi⟩ := extras cs xs ys hm hn
  have need := need_spec inv hh hk links valid ho hi
  have eq : rx.length = ry.length := by
    have ha := inv.outer.length_eq
    have hb := inv.inner.length_eq
    rw [available, length_append, aux_count, length_range, ← links] at ha hb
    rw [ho.length_eq, length_append] at ha
    rw [hi.length_eq, length_append] at hb
    have := equal_tips ss valid
    omega
  have massEq : packetValue (rx.zip ry) = 2 * (ss.map Start.need).sum := by
    rw [group_mass, map_fst_zip eq.le, map_snd_zip eq.ge]
    have h := inv.total
    rw [mass_perm ho, mass_perm hi, mass_append, mass_append, ← links] at h
    have := requirements ss (fun q hq => (need q hq).1)
    have := extra_mass ss
    omega
  obtain ⟨qs,perm,proper'⟩ := gather (rx.zip ry) (by omega)
  have px := perm.map Prod.fst
  have py := perm.map Prod.snd
  rw [map_fst_zip eq.le] at px
  rw [map_snd_zip eq.ge] at py
  refine ⟨ss,qs,links,valid,ho.trans (px.symm.append_left _),hi.trans (py.symm.append_left _),
    need,?_,?_⟩
  · intro q hq
    refine ⟨proper' _ hq,packet_bound inv hh (proper' _ hq) ?_⟩
    intro r hr
    have hm : r ∈ qs.flatten := mem_flatten.mpr ⟨q,hq,hr⟩
    exact ⟨ho.symm.subset (mem_append_right _ (px.subset (mem_map.mpr ⟨_,hm,rfl⟩))),
      hi.symm.subset (mem_append_right _ (py.subset (mem_map.mpr ⟨_,hm,rfl⟩)))⟩
  · have h : packetValue qs.flatten = packetValue (rx.zip ry) := (perm.map pairValue).sum_nat
    have := packet_balance qs proper'
    omega

#print axioms prepare

/-- Values are indexed from zero. Only entries in range are used. -/
def item {α : Type} [Inhabited α] (l : List α) (i : ℕ) := l[i]?.getD default

theorem item_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (hi : i < l.length) :
    item l i ∈ l := by
  rw [item, getElem?_eq_getElem hi]
  exact getElem_mem hi

theorem indexed_map {α β : Type} [Inhabited α] (l : List α) (f : α → β) :
    (range l.length).map (fun i => f (item l i)) = l.map f := by
  refine ext_getElem (by simp) ?_
  intro i _ hi
  rw [length_map] at hi
  rw [getElem_map, getElem_range, getElem_map, item, getElem?_eq_getElem hi]
  rfl

theorem total_map (f : ℕ → ℕ) (n : ℕ) : total f n = ((range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih, range_succ, map_append, sum_append, map_singleton, sum_singleton]

def rowAux (q : Packet) := (item q 0).1

def names (qs : List Packet) (i : ℕ) :=
  if i < qs.length then (rowAux (item qs i)).first
  else (rowAux (item qs (i - qs.length))).last

theorem name_list (qs : List Packet) :
    ((range (2 * qs.length)).map (names qs)).Perm ((qs.map rowAux).flatMap Aux.marks) := by
  have one : (range qs.length).map (names qs) = qs.map (fun q => (rowAux q).first) := by
    refine (map_congr_left ?_).trans (indexed_map _ _)
    intro i hi
    exact if_pos (mem_range.mp hi)
  have two : (range qs.length).map (fun i => names qs (qs.length + i)) =
      qs.map (fun q => (rowAux q).last) := by
    refine (map_congr_left ?_).trans (indexed_map _ _)
    intro i _
    rw [names, if_neg (by omega), Nat.add_sub_cancel_left]
  rw [Nat.two_mul, range_add, map_append, one, map_map]
  have h := map_append_flatMap_perm qs (fun q => (rowAux q).first) (fun q => [(rowAux q).last])
  rw [← map_eq_flatMap] at h
  rw [flatMap_map]
  exact (Perm.refl _ |>.append (Perm.of_eq two)).trans h

private theorem chosen_sublist {qs : List Packet} (hq : ∀ q ∈ qs, proper q) :
    (qs.map rowAux).Sublist (qs.flatten.map Prod.fst) := by
  induction qs with
  | nil => exact .slnil
  | cons q qs ih =>
    obtain ⟨h,hh⟩ := forall_mem_cons.mp hq
    have hm : rowAux q ∈ q.map Prod.fst := mem_map.mpr ⟨_, item_mem h.1, rfl⟩
    rw [flatten_cons, map_append, map_cons]
    exact (singleton_sublist.mpr hm).append (ih hh)

theorem Prepared.named {qs : List Packet} (prep : Prepared K D h cs xs ys ss qs)
    (inv : Inventory k K D h cs xs ys) :
    Inside 0 (2*k-1) ((range (2 * qs.length)).map (names qs)) := by
  let chosen := (qs.map rowAux).flatMap Aux.marks
  have sub := (chosen_sublist (fun q hq => (prep.pairs q hq).1)).flatMap Aux.marks
  have bound : chosen.Sublist ((ss.flatMap (Start.used false) ++ qs.flatten.map Prod.fst).flatMap
      Aux.marks) := sub.trans ((sublist_append_right _ _).flatMap Aux.marks)
  have hx := (prep.outer.symm.flatMap_right Aux.marks).append_left (cs.flatMap (Link.marks false))
  have hp := hx.trans inv.outer
  have hs := bound.trans (sublist_append_right (cs.flatMap (Link.marks false)) _)
  have hm := name_list qs
  refine ⟨hm.symm.nodup ((hp.symm.nodup nodup_range).sublist hs), ?_⟩
  rw [interval_zero]
  exact hm.subset.trans (hs.subset.trans hp.subset)

def needAt (ss : List Start) (i : ℕ) := (item ss i).need

def valueAt (qs : List Packet) (i : ℕ) := half (item qs i)

theorem Prepared.indexed {qs : List Packet} (prep : Prepared K D h cs xs ys ss qs) :
    (∀ i < cs.length, K*h ≤ weight D*h + 2 * needAt ss i) ∧
    (∀ i < qs.length, 0 < valueAt qs i) ∧
    (∀ i < qs.length, valueAt qs i ≤ weight D*h) ∧
    total (needAt ss) cs.length = total (valueAt qs) qs.length := by
  rw [← prep.links, length_map]
  refine ⟨fun _ hi => (prep.needs _ (item_mem hi)).2.2, fun _ hi =>
    (prep.pairs _ (item_mem hi)).2.1, fun _ hi => (prep.pairs _ (item_mem hi)).2.2, ?_⟩
  rw [total_map, total_map, show (range ss.length).map (needAt ss) = _ from
    indexed_map ss Start.need, show (range qs.length).map (valueAt qs) = _ from
    indexed_map qs half]
  exact prep.balance

#print axioms Prepared.named
#print axioms Prepared.indexed

/-- The two openings supply credited paths, before any packet decisions.
All the remaining numerical choices are made here. -/
def PacketAssembly : Prop :=
  ∃ F V L : ℕ, 0 < F ∧
    ∀ {C D K N h k s n₁ n₂ : ℕ} {old₁ old₂ : List ℕ},
      Fit C D K N h k s n₁ n₂ → threshold F C D ≤ K →
      3 * V ≤ k → 128 * C * (L + 8) ≤ h →
      old₁.Perm (range (n₁ - k)) → old₂.Perm (range (n₂ - k)) →
      ∃ v R A B, Allocation F V L C D N h k s n₁ n₂ v R A B ∧
        ∀ (cs : List Link) (xs ys : List Aux), cs.length = s → Inventory k K D h cs xs ys →
        ∃ ss qs j d, Prepared K D h cs xs ys ss qs ∧
          Plan (needAt ss) (valueAt qs) s qs.length (weight D * h) (reserve C D) j d ∧
          ∀ mate : ℕ → ℕ, ((range (3 * v)).map mate).Perm (range (3 * v)) →
          ∃ ps ws len, Adjusted (3 * v) (4 * R + A) s qs.length (reserve C D)
              (needAt ss) (valueAt qs) j (names qs) len ∧
            Joined (3 * v) k N n₁ n₂ (4 * R + A) B old₁ old₂ mate ps ws len

theorem packet_assembly (h : IntervalPrinciple) : PacketAssembly := by
  obtain ⟨F,V,L,hf,run⟩ := scaled_assembly h
  refine ⟨F,V,L,hf,?_⟩
  intro C D K N h k s n₁ n₂ old₁ old₂ fit hK hk hh ho hi
  obtain ⟨v,R,A,B,alloc,applyPlan⟩ := run fit hK hk hh ho hi
  refine ⟨v,R,A,B,alloc,?_⟩
  intro cs xs ys eq inv
  have hc := fit.positive
  have hh' : 0 < h := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hh
  have he : weight D ≤ K := by
    have h₁ := Nat.le_mul_of_pos_left (weight D) (show 0 < 2 * (reserve C D + 1) + 1 by omega)
    unfold threshold at hK
    omega
  obtain ⟨ss,qs,prep⟩ := prepare inv hh' he (by rw [eq]; exact alloc.sparse)
  have hidx := prep.indexed
  have hn := prep.named inv
  rw [eq] at hidx
  rw [← alloc.width] at hn
  obtain ⟨j,d,plan,meet⟩ := applyPlan hidx.1 hidx.2.1 hidx.2.2.1 hidx.2.2.2 hn
  exact ⟨ss,qs,j,d,prep,plan,meet⟩

#print axioms packet_assembly

end Cut.Join
