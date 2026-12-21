import Cut.JoinForest

/-!
Geometric joining lemma. The openings supply short chains, incidence
paths at the ends of the long chains, and auxiliary paths. The two
inventories of labels and differences are for these original paths.
The conclusion is a labeling of the prescribed indexed subdivision.
-/

namespace Cut.Join

open List Exchange G57

variable {m k n₁ n₂ N A B K D h H M r : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux}
    {ss : List Start} {qs : List Packet} {j d mate len : ℕ → ℕ} {ps ws : List Path}
    {L : ChainLengths m} {p : SkeletonShape m} {stem aux : Paths}
    {tip : Option (Fin m) → ℕ} {short : List (Fin m)} {name : ℕ → Fin m}
    {w : Fin m → List Edge} {f : ℕ → List Edge} {mid : ℕ → List ℕ} {g : ℕ → List Edge}

structure Openings (u : Layout (2*k-1) N n₁ n₂ A B) (old₁ old₂ : List ℕ)
    (L : ChainLengths m) (p : SkeletonShape m) (r : ℕ)
    (cs : List Link) (xs ys : List Aux)
    (tip : Option (Fin m) → ℕ) (short : List (Fin m)) (name : ℕ → Fin m)
    (w : Fin m → List Edge) (stem aux : Paths) : Prop where
  split : (short ++ (range cs.length).map name).Perm (finRange m)
  size : ∀ i ∈ short, (w i).length = L.len i
  walk : ∀ i ∈ short, Walk (tip (some i)) (tip (p i)) (w i)
  target : ∀ i < cs.length, (item cs i).target = L.len (name i)
  forest : Forest u stem aux cs xs ys (fun i => tip (some (name i))) (fun i => tip (p (name i)))
  labels : (tip none :: ((short.flatMap w).map Prod.fst ++ oldPoints u stem aux cs xs ys)).Perm
    u.oldLabels
  paid : ((short.flatMap w ++ oldEdges stem aux cs xs ys).map gap).Perm
    (old₁.map (N - ·) ++ old₂.map Nat.succ)
  exceptions : ((short.flatMap w ++ oldEdges stem aux cs xs ys).filter (missed u.cut)).length = r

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

theorem Openings.indexed (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux)
    (br : Bridges u old₁ old₂ mate len f mid)
    (z : Segments u stem aux cs xs ys (fun i => tip (some (name i)))
      (fun i => tip (p (name i))) f mid g) :
    Indexed L p (N+1) r := by
  obtain ⟨v,vs,vl,hv⟩ := combine g w op.split
  have hc := z.fees
  rw [codes,codes,codes,← map_append] at hc
  obtain ⟨gap_eq,exc_eq⟩ := components hc
  apply Words.indexed (tip := tip) (w := v) (c := u.cut)
  constructor
  · intro i
    rcases mem_append.mp (op.split.symm.subset (mem_finRange i)) with hi | hi
    · rw [vs i hi,op.size i hi]
    · obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
      rw [mem_range] at ht
      rw [vl t ht,z.length t ht,op.target t ht]
  · intro i
    rcases mem_append.mp (op.split.symm.subset (mem_finRange i)) with hi | hi
    · rw [vs i hi]
      exact op.walk i hi
    · obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
      rw [mem_range] at ht
      rw [vl t ht]
      exact z.walk t ht
  · refine ((hv.map _).cons _).trans (Perm.trans ?_ br.labels)
    rw [map_append]
    refine ((z.labels.append_left _).cons _).trans ?_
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

#print axioms Openings.indexed

theorem Complete.indexed (h₀ : Complete k K D N h n₁ n₂ A B H M old₁ old₂
    cs xs ys ss qs j d mate len ps ws)
    (hi : old₂.Perm (range (n₂-k)))
    (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux) :
    Indexed L p (N+1) r := by
  obtain ⟨f,mid,br⟩ := h₀.joined.bridges u rfl hi
  obtain ⟨g,hg⟩ := h₀.segments br op.forest
  exact op.indexed br hg

section Repartition

variable {A' B' : ℕ} (size : n₁ + 2*A'*(2*k-1) + (n₂ + 2*B'*(2*k-1)) = N+1)

def Layout.repartition (u : Layout (2*k-1) N n₁ n₂ A B)
    (size : n₁ + 2*A'*(2*k-1) + (n₂ + 2*B'*(2*k-1)) = N+1) :
    Layout (2*k-1) N n₁ n₂ A' B' :=
  ⟨u.x₁,u.y₁,u.x₂,u.y₂,u.outer,u.inner,u.left,u.right,size,u.positive⟩

theorem Layout.repartition_width : (u.repartition size).width = u.width := by
  have he := u.size
  have he' := size
  rw [Nat.mul_assoc 2 A,Nat.mul_assoc 2 B] at he
  rw [Nat.mul_assoc 2 A',Nat.mul_assoc 2 B'] at he'
  simp only [Layout.width,repartition]
  omega

theorem Openings.repartition
    (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux) :
    Openings (u.repartition size) old₁ old₂ L p r cs xs ys tip short name w stem aux := by
  have hc : (u.repartition size).cut = u.cut := by
    rw [Layout.cut,Layout.repartition_width]
    rfl
  have hm : (u.repartition size).mark = u.mark := by
    funext s x
    rw [Layout.mark,Layout.inY,Layout.repartition_width]
    rfl
  refine ⟨op.split,op.size,op.walk,op.target,⟨?_,?_,?_⟩,?_,op.paid,?_⟩
  · simp only [anchored,hm]
    exact op.forest.left
  · simp only [anchored,hm]
    exact op.forest.right
  · simp only [original,hm]
    exact op.forest.paths
  · have hs : stemLabels (u.repartition size) stem = stemLabels u stem := by
      funext i
      rw [stemLabels,hm]
      rfl
    have hp : points (u.repartition size) aux = points u aux := by
      funext i
      rw [points,hm]
      rfl
    simp only [oldPoints,hs,hp,Layout.oldLabels,hc,Layout.repartition_width]
    exact op.labels
  · rw [hc]
    exact op.exceptions

end Repartition

/-- Neither the paths nor their original coordinates depend on the
division of the free space between the two openings. -/
def GeometricJoining : Prop :=
  ∃ F V R : ℕ, 0 < F ∧
    ∀ {m C D K N h k n₁ n₂ A B r : ℕ}
      {u : Layout (2*k-1) N n₁ n₂ A B}
      {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux}
      {L : ChainLengths m} {p : SkeletonShape m} {stem aux : Paths}
      {tip : Option (Fin m) → ℕ} {short : List (Fin m)} {name : ℕ → Fin m}
      {w : Fin m → List Edge},
      Fit C D K N h k cs.length n₁ n₂ → threshold F C D ≤ K →
      3 * V ≤ k → 128 * C * (R + 8) ≤ h →
      old₁.Perm (range (n₁-k)) → old₂.Perm (range (n₂-k)) →
      Raw k K D N h n₁ n₂ cs xs ys →
      Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux → Indexed L p (N+1) r

theorem geometric_joining (intervals : IntervalPrinciple) : GeometricJoining := by
  obtain ⟨F,V,R,hf,run⟩ := joining_of_intervals intervals
  refine ⟨F,V,R,hf,?_⟩
  intro m C D K N h k n₁ n₂ A B r u old₁ old₂ cs xs ys L p stem aux tip short name w
    fit hK hk hh ho hi raw op
  obtain ⟨v,j₀,A',B',ss,qs,j,d,mate,len,ps,ws,alloc,h₀⟩ := run fit hK hk hh ho hi raw
  have hs := alloc.size
  rw [alloc.width] at hs
  exact h₀.indexed hi (op.repartition hs)

#print axioms Complete.indexed
#print axioms geometric_joining

end Cut.Join
