import Cut.FinePassGather

/-!
The extra paths that connect two incidences in the same opening have
even lengths and carry zero charge. Repack the remaining rows in pairs
of opposite signs or single even rows. The total values agree, so the
same connection demands are valid.
-/

namespace Cut.Join

open List Exchange Packets Transfers

variable {k K D h : ℕ} {cs : List Link} {xs ys : List Aux} {ss : List Start}
    {w : Aux → ℤ} {qs : List Packet}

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

theorem Start.even_extra {q : Start} (hq : q.ok) {x : Aux} (hx : x ∈ q.used true) :
    x.value % 2 = 0 := by
  rw [Start.used] at hx
  split at hx
  · contradiction
  · cases e : q.extra with
    | none => simp [e] at hx
    | some y =>
      have : x = y := by simpa [e] using hx
      rw [Start.ok,e] at hq
      exact this.symm ▸ hq.2

private theorem zero_sum {α : Type} {f : α → ℤ} {l : List α}
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,h⟩ := forall_mem_cons.mp h
    rw [map_cons,sum_cons,hx,ih h,zero_add]

theorem Prepared.neutral_rows (prep : Prepared K D h cs xs ys ss qs)
    (inv : Inventory k K D h cs xs ys) (signs : Signed w ys) :
    RowSigns w qs.flatten ∧ neutral w qs.flatten := by
  constructor
  · intro r hr
    have hx := prep.outer.symm.subset (mem_append_right _ (mem_map.mpr ⟨_,hr,rfl⟩))
    have hy := prep.inner.symm.subset (mem_append_right _ (mem_map.mpr ⟨_,hr,rfl⟩))
    obtain ⟨lo,hi,par⟩ := signs.2 _ hy
    refine ⟨lo,hi,?_⟩
    have := inv.evenOuter _ hx
    unfold pairValue
    omega
  · have h := (prep.inner.map w).sum_eq
    have hx : ((ss.flatMap (Start.used true)).map w).sum = 0 := by
      apply zero_sum
      intro x hx
      have hy := prep.inner.symm.subset (mem_append_left _ hx)
      obtain ⟨q,hq,hx⟩ := mem_flatMap.mp hx
      exact (signs.2 _ hy).2.2.mp (Start.even_extra (prep.extras _ hq) hx)
    rw [map_append,sum_append,hx,zero_add,map_map,signs.1] at h
    exact h.symm

theorem neutral_prepare (inv : Inventory k K D h cs xs ys)
    (hh : 0 < h) (hk : weight D ≤ K) (sparse : 8 * cs.length ≤ k)
    (signs : Signed w ys) :
    ∃ ss qs, Prepared K D h cs xs ys ss qs ∧ ∀ q ∈ qs, neutral w q := by
  obtain ⟨ss,rs,old⟩ := prepare inv hh hk sparse
  obtain ⟨rows,bal⟩ := old.neutral_rows inv signs
  obtain ⟨qs,perm,props⟩ := gather_neutral w _ rows bal
  have hx := old.outer.trans ((perm.symm.map Prod.fst).append_left _)
  have hy := old.inner.trans ((perm.symm.map Prod.snd).append_left _)
  refine ⟨ss,qs,⟨old.links,old.extras,hx,hy,old.needs,?_,?_⟩,fun q hq => (props q hq).2⟩
  · intro q hq
    have ok := (props q hq).1
    refine ⟨ok,packet_bound inv hh ok ?_⟩
    intro r hr
    have hmem : r ∈ qs.flatten := mem_flatten.mpr ⟨q,hq,hr⟩
    exact ⟨hx.symm.subset (mem_append_right _ (mem_map.mpr ⟨_,hmem,rfl⟩)),
      hy.symm.subset (mem_append_right _ (mem_map.mpr ⟨_,hmem,rfl⟩))⟩
  · have he : packetValue qs.flatten = packetValue rs.flatten := (perm.map pairValue).sum_nat
    rw [packet_balance qs (fun q hq => (props q hq).1),
      packet_balance rs (fun q hq => (old.pairs q hq).1)] at he
    rw [old.balance]
    omega

#print axioms neutral_prepare

end Cut.Join
