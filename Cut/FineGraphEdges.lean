import Cut.FineGraphBase

/-!
Lengths and disjointness of exceptional edges pass to the original
graph through the unordered edge set. To recognize an exception by
length we use the fact that every length occurs just once.
-/

namespace Cut.Count

open List Join G57

variable {N c r : ℕ} {es : List Edge}

private theorem length_test (paid : (es.map gap).Perm ((range N).map Nat.succ))
    (lengths : ((es.filter (missed c)).map gap).Perm ((range r).map Nat.succ))
    {e : Edge} (he : e ∈ es) :
    missed c e = true ↔ gap e ≤ r := by
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := mem_map.mp (lengths.subset
      (mem_map.mpr ⟨e,mem_filter.mpr ⟨he,hm⟩,rfl⟩))
    rw [mem_range] at hi
    omega
  · intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp (paid.subset (mem_map.mpr ⟨e,he,rfl⟩))
    obtain ⟨z,hz,hg⟩ := mem_map.mp (lengths.symm.subset
      (mem_map.mpr ⟨i,mem_range.mpr (by omega),hi⟩))
    have hn := paid.symm.nodup (nodup_range.map Nat.succ_injective)
    have eq : z = e := inj_on_of_nodup_map hn (mem_filter.mp hz).1 he hg
    subst z
    exact (mem_filter.mp hz).2

private theorem matching_test (matchEdges : (es.flatMap fun e => [e.1,e.2]).Nodup)
    {a b : Edge} (ha : a ∈ es) (hb : b ∈ es) {x : ℕ} (hx : x ∈ [a.1,a.2])
    (hx' : x ∈ [b.1,b.2]) : a = b := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rw [flatMap_cons] at matchEdges
    obtain ⟨_,nd,sep⟩ := nodup_append.mp matchEdges
    rcases mem_cons.mp ha with rfl | ha' <;> rcases mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (sep x hx x (mem_flatMap.mpr ⟨_,hb',hx'⟩) rfl).elim
    · exact (sep x hx' x (mem_flatMap.mpr ⟨_,ha',hx⟩) rfl).elim
    · exact ih nd ha' hb'

variable {V : Type*} [Fintype V] {T : SimpleGraph V} {f : Label V}

theorem graph_exceptions (edges : code T f = {a | ∃ e ∈ es, s(e.1,e.2) = a})
    (paid : (es.map gap).Perm ((range N).map Nat.succ))
    (lengths : ((es.filter (missed c)).map gap).Perm ((range r).map Nat.succ))
    (matching : ((es.filter (missed c)).flatMap fun e => [e.1,e.2]).Nodup) :
    (∀ x y, T.Adj x y → (sameSide f c s(x,y) ↔ edgeLength f s(x,y) ≤ r)) ∧
    (∀ x y z, T.Adj x y → T.Adj x z → sameSide f c s(x,y) → sameSide f c s(x,z) → y = z) := by
  have get (x y : V) (h : T.Adj x y) :
      ∃ e ∈ es, s(e.1,e.2) = s((f x).val,(f y).val) ∧ (f x).val ∈ [e.1,e.2] ∧
        (sameSide f c s(x,y) ↔ missed c e = true) ∧ edgeLength f s(x,y) = gap e := by
    have hm := (code_adj T f x y).mpr h
    rw [edges] at hm
    obtain ⟨e,he,eq⟩ := hm
    refine ⟨e,he,eq,?_⟩
    rw [sameSide_mk,edgeLength_mk]
    rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [missed,gap,h₁,h₂]
    · simp only [missed,gap,h₁,h₂,decide_eq_true_eq]
      exact ⟨by simp,Iff.comm,by omega⟩
  constructor
  · intro x y h
    obtain ⟨e,he,_,_,hm,hg⟩ := get _ _ h
    rw [hm,hg]
    exact length_test paid lengths he
  · intro x y z hxy hxz h₁ h₂
    obtain ⟨a,ha,ea,hx,ma,_⟩ := get _ _ hxy
    obtain ⟨b,hb,eb,hx',mb,_⟩ := get _ _ hxz
    have he := matching_test matching (mem_filter.mpr ⟨ha,ma.mp h₁⟩)
      (mem_filter.mpr ⟨hb,mb.mp h₂⟩) hx hx'
    subst b
    apply f.injective
    apply Fin.ext
    rcases Sym2.eq_iff.mp (ea.symm.trans eb) with h | h <;> omega

#print axioms graph_exceptions

end Cut.Count
