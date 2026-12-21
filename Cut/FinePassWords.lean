import Cut.FinePassForest
import Cut.FinePassBase
import Cut.JoinIndexed

/-!
The long chains already contain all r exceptional edges supplied by
the inner auxiliary paths. Thus the short chains have none. The
exceptional list permutation gives both the exact lengths and the
matching condition on the finished subdivision.
-/

namespace Cut.Join

open List Exchange G57

variable {m k n₁ n₂ N A B K D h H M r : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux}
    {ss : List Start} {qs : List Packet} {j d mate len : ℕ → ℕ} {ps ws : List Path}
    {L : ChainLengths m} {p : SkeletonShape m} {stem aux : Paths}
    {tip : Option (Fin m) → ℕ} {short : List (Fin m)} {name : ℕ → Fin m}
    {w : Fin m → List Edge} {f : ℕ → List Edge} {mid : ℕ → List ℕ} {g : ℕ → List Edge}

private theorem combine {n : ℕ} (g : ℕ → List Edge) (w : Fin m → List Edge)
    (he : (short ++ (range n).map name).Perm (finRange m)) :
    ∃ v : Fin m → List Edge, (∀ i ∈ short, v i = w i) ∧ (∀ i < n, v (name i) = g i) ∧
      ((finRange m).flatMap v).Perm (short.flatMap w ++ (range n).flatMap g) := by
  obtain ⟨_,nd,hsep⟩ := nodup_append.mp (he.symm.nodup (nodup_finRange m))
  have hv (i : Fin m) : ∃ es : List Edge, (i ∈ short → es = w i) ∧
      ∀ j < n, name j = i → es = g j := by
    rcases mem_append.mp (he.symm.subset (mem_finRange i)) with hi | hi
    · exact ⟨w i,fun _ => rfl,fun j hj h => (hsep i hi i
        (mem_map.mpr ⟨j,mem_range.mpr hj,h⟩) rfl).elim⟩
    · obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
      refine ⟨g t,fun h => (hsep _ h _ (mem_map.mpr ⟨t,ht,rfl⟩) rfl).elim,?_⟩
      intro j hj eq
      exact congrArg g (inj_on_of_nodup_map nd ht (mem_range.mpr hj) eq.symm)
  let v := fun i => Classical.choose (hv i)
  have short_eq (i) (hi : i ∈ short) : v i = w i := (Classical.choose_spec (hv i)).1 hi
  have long_eq (j) (hj : j < n) : v (name j) = g j :=
    (Classical.choose_spec (hv (name j))).2 j hj rfl
  refine ⟨v,short_eq,long_eq,(he.symm.flatMap_right _).trans (Perm.of_eq ?_)⟩
  rw [flatMap_append,flatMap_map,flatMap_congr short_eq]
  exact congrArg (_ ++ ·) (flatMap_congr (fun i hi => long_eq i (mem_range.mp hi)))

private theorem components {c : ℕ} {es fs : List Edge}
    (h : (codes c es).Perm (codes c fs)) :
    (es.map gap).Perm (fs.map gap) ∧ (es.filter (missed c)).length =
      (fs.filter (missed c)).length := by
  constructor
  · have hg := h.map Prod.fst
    rw [codes,codes,map_map,map_map] at hg
    exact hg
  · have he := (h.filter Prod.snd).length_eq
    rw [codes,codes,filter_map,filter_map,length_map,length_map] at he
    exact he

def FineWords {m : ℕ} (L : ChainLengths m) (p : SkeletonShape m) (N c r : ℕ)
    (tip : Option (Fin m) → ℕ) (w : Fin m → List Edge) : Prop :=
  Words L p N c r tip w ∧
  ((((finRange m).flatMap w).filter (missed c)).map gap).Perm ((range r).map Nat.succ) ∧
  ((((finRange m).flatMap w).filter (missed c)).flatMap fun e => [e.1,e.2]).Nodup ∧
  ∀ i, balance c (w i) = 0

theorem Openings.with_fine (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux)
    (br : Bridges u old₁ old₂ mate len f mid)
    (z : Segments u stem aux cs xs ys (fun i => tip (some (name i)))
      (fun i => tip (p (name i))) f mid g ∧
        ∀ e ∈ (range (2*k-1)).flatMap f, Drawn ((range cs.length).flatMap g) e)
    (fine : Fine u.cut r ys aux)
    (exc : (((range cs.length).flatMap g).filter (missed u.cut)).Perm
      ((ys.flatMap fun y => piece aux (true,y)).filter (missed u.cut)))
    (per_chain : ∀ i < cs.length, balance u.cut (g i) = 0) :
    ∃ v, FineWords L p N u.cut r tip v ∧
      ∀ e ∈ (range (2*k-1)).flatMap f, Drawn ((finRange m).flatMap v) e := by
  obtain ⟨v,vs,vl,hv⟩ := combine g w op.split
  have hc := z.1.fees
  rw [codes,codes,codes,← map_append] at hc
  obtain ⟨gap_eq,exc_eq⟩ := components hc
  refine ⟨v,?_,?_⟩
  rotate_left
  · intro e he
    exact (z.2 e he).mono (fun _ hx => hv.symm.subset (mem_append_right _ hx))
  have hw : Words L p N u.cut r tip v := by
    constructor
    · intro i
      rcases mem_append.mp (op.split.symm.subset (mem_finRange i)) with hi | hi
      · rw [vs i hi,op.size i hi]
      · obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
        rw [mem_range] at ht
        rw [vl t ht,z.1.length t ht,op.target t ht]
    · intro i
      rcases mem_append.mp (op.split.symm.subset (mem_finRange i)) with hi | hi
      · rw [vs i hi]
        exact op.walk i hi
      · obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
        rw [mem_range] at ht
        rw [vl t ht]
        exact z.1.walk t ht
    · refine ((hv.map _).cons _).trans (Perm.trans ?_ br.labels)
      rw [map_append]
      refine ((z.1.labels.append_left _).cons _).trans ?_
      rw [← append_assoc,← cons_append]
      exact op.labels.append_right _
    · refine (hv.map _).trans (Perm.trans ?_ br.paid)
      rw [map_append]
      refine (gap_eq.append_left _).trans ?_
      rw [map_append,← append_assoc,← map_append]
      exact op.paid.append_right _
    · exact u.cut_lt
    · rw [(hv.filter _).length_eq,filter_append,length_append,exc_eq,
        filter_append,length_append,br.crossed,Nat.add_zero,← length_append,← filter_append]
      exact op.exceptions
  have length₁ := fine.lengths.length_eq
  rw [length_map,length_map,length_range] at length₁
  have length₂ := hw.exceptions
  rw [(hv.filter _).length_eq,filter_append,length_append,exc.length_eq,length₁] at length₂
  have none : (short.flatMap w).filter (missed u.cut) = [] :=
    length_eq_zero_iff.mp (by omega)
  have he := hv.filter (missed u.cut)
  rw [filter_append,none,nil_append] at he
  have final := he.trans exc
  refine ⟨hw,(final.map gap).trans fine.lengths,
    (final.symm.flatMap_right _).nodup fine.matching,?_⟩
  intro i
  rcases mem_append.mp (op.split.symm.subset (mem_finRange i)) with hi | hi
  · rw [filter_flatMap] at none
    rw [vs i hi,balance,flatMap_eq_nil_iff.mp none _ hi]
    rfl
  · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    rw [mem_range] at hj
    rw [vl j hj]
    exact per_chain j hj

theorem Complete.with_fine (h₀ : Complete k K D N h n₁ n₂ A B H M old₁ old₂
    cs xs ys ss qs j d mate len ps ws)
    (hi : old₂.Perm (range (n₂-k)))
    (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux)
    (fine : Fine u.cut r ys aux)
    (crossing : ∀ c ∈ cs, (stemEdges stem c).filter (missed u.cut) = [])
    (outer_free : ∀ x ∈ xs, (piece aux (false,x)).filter (missed u.cut) = [])
    (signs : Signed (charge u.cut aux) ys)
    (good : ∀ q ∈ qs, neutral (charge u.cut aux) q) :
    ∃ v, FineWords L p N u.cut r tip v ∧
      (∀ e ∈ ps.flatMap Path.edges,
        Drawn ((finRange m).flatMap v) (u.outX e.1,u.outY e.2)) ∧
      (∀ e ∈ ws.flatMap Path.edges,
        Drawn ((finRange m).flatMap v) (u.inY e.1,u.inX e.2)) := by
  obtain ⟨f,mid,br,outer,inner⟩ := h₀.joined.bridges_with_edges u rfl hi
  obtain ⟨g,hg,hdraw,hex⟩ := h₀.segments_fine br op.forest crossing
  obtain ⟨exc,per_chain⟩ := h₀.exceptional_lists outer_free signs good hex
  obtain ⟨v,hv,seen⟩ := op.with_fine br ⟨hg,hdraw⟩ fine exc per_chain
  exact ⟨v,hv,fun e he => (outer e he).trans seen,fun e he => (inner e he).trans seen⟩

#print axioms Complete.with_fine

end Cut.Join
