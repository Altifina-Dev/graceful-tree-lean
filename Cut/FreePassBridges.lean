import Cut.JoinBridges

/-!
Preserving the actual edges in the geometric construction of JoinBridges.
Retain the permutation of the oriented bridge lists, then forget
orientation as each bridge can be traversed in either direction.
-/

namespace Cut.Join

open List Exchange

variable {p k N n₁ n₂ A B : ℕ} {u : Layout p N n₁ n₂ A B}
    {old₁ old₂ : List ℕ} {mate len : ℕ → ℕ} {ps qs : List Path}

def Drawn (es : List Edge) (e : Edge) : Prop :=
  ∃ x ∈ es, s(e.1,e.2) = s(x.1,x.2)

variable {e : Edge} {es fs : List Edge}

theorem Drawn.of_mem (hm : e ∈ es) : Drawn es e := ⟨e,hm,rfl⟩

theorem Drawn.mono (h : Drawn es e) (incl : es ⊆ fs) : Drawn fs e := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,incl hx,he⟩

theorem Drawn.trans (h : Drawn es e) (incl : ∀ x ∈ es, Drawn fs x) : Drawn fs e := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨y,hy,hxy⟩ := incl x hx
  exact ⟨y,hy,he.trans hxy⟩

theorem Drawn.swap (h : Drawn es e) : Drawn (es.map Prod.swap) e := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨_,mem_map.mpr ⟨x,hx,rfl⟩,he.trans (Sym2.eq_swap ..)⟩

theorem Drawn.reflect (h : Drawn es e) : Drawn (Join.reflect es) e :=
  (h.mono (List.reverse_perm es).symm.subset).swap

theorem drawn_path (f g : ℕ → ℕ) {q : Path} (he : e ∈ q.edges) :
    Drawn (draw f g q) (f e.1,g e.2) := by
  induction q with
  | stop => contradiction
  | step x y q ih =>
    rw [Path.edges,mem_cons,mem_cons] at he
    rw [draw]
    rcases he with rfl | rfl | he
    · exact Drawn.of_mem (mem_cons_self ..)
    · exact ⟨_,mem_cons_of_mem _ (mem_cons_self ..),Sym2.eq_swap ..⟩
    · exact (ih he).mono (fun _ hm => mem_cons_of_mem _ (mem_cons_of_mem _ hm))

theorem drawn_list (f g : ℕ → ℕ) (he : e ∈ ps.flatMap Path.edges) :
    Drawn (ps.flatMap (draw f g)) (f e.1,g e.2) := by
  obtain ⟨q,hq,he⟩ := mem_flatMap.mp he
  exact (drawn_path f g he).mono (fun _ hm => mem_flatMap.mpr ⟨_,hq,hm⟩)

private theorem to_gaps {xs ys : List ℕ} (h : (xs ++ ys.map (reverseIndex N)).Perm (range N))
    (hy : ys ⊆ range N) :
    (xs.map (N - ·) ++ ys.map Nat.succ).Perm ((range N).map Nat.succ) := by
  have hc := (h.map (N - ·))
  rw [map_append,map_map] at hc
  refine Perm.trans (Perm.of_eq ?_) (hc.trans (Perm.trans (Perm.of_eq ?_)
    ((reverse_perm N).map Nat.succ)))
  · congr 1
    apply map_congr_left
    intro i hi
    have := mem_range.mp (hy hi)
    simp only [Function.comp_def,reverseIndex]
    omega
  · rw [map_map]
    apply map_congr_left
    intro i hi
    rw [mem_range] at hi
    simp only [Function.comp_def,reverseIndex]
    omega

namespace Layout

variable (u) {q w : ℕ → Path}

private theorem points (hq : ((range p).map q).Perm ps) (hw : ((range p).map w).Perm qs)
    (ho : Cover p (k-1) A ps) (hi : Cover p (k-1) B qs) :
    (u.oldLabels ++ (range p).flatMap (fun i => u.interior (q i) (w i))).Perm
      (range (N+1)) := by
  have a := draw_inventory u.outX u.outY ho
  have b := draw_inventory u.inY u.inX hi
  rw [map_flatMap] at a b
  apply Perm.trans _ u.labels
  apply Perm.append_left
  refine (flatMap_append_perm _ _ _).symm.trans (?_ : Perm (_ ++ _) _)
  have h₁ := hq.flatMap_right (fun v => (draw u.outX u.outY v).map Prod.snd)
  have h₂ := hw.flatMap_right (fun v => (draw u.inY u.inX v).map Prod.snd)
  rw [flatMap_map] at h₁ h₂
  exact (h₁.trans a).append (Perm.trans (Perm.flatMap_left _ (fun _ _ =>
    List.reverse_perm _)) (h₂.trans b))

private theorem edges (hq : ((range p).map q).Perm ps) (hw : ((range p).map w).Perm qs)
    (hm : ((range p).map mate).Perm (range p)) (γ : ℕ → ℕ) :
    ((range p).flatMap (fun i => u.bridge (mate i) (γ (mate i)) (q i) (w i))).Perm
      (ps.flatMap (draw u.outX u.outY) ++ u.roads γ ++
        (qs.flatMap (draw u.inY u.inX)).map Prod.swap) := by
  have h₁ := hq.flatMap_right (draw u.outX u.outY)
  have h₂ := hw.flatMap_right (fun v => (draw u.inY u.inX v).map Prod.swap)
  have h₃ := hm.map (fun i => u.edge i (γ i))
  rw [flatMap_map] at h₁ h₂
  rw [map_map, map_eq_flatMap] at h₃
  rw [map_flatMap]
  refine (flatMap_append_perm _ _ _).symm.trans (Perm.append ?_ ?_)
  · exact (flatMap_append_perm _ _ _).symm.trans (h₁.append h₃)
  · exact Perm.trans (Perm.flatMap_left _ (fun _ _ =>
      (List.reverse_perm _).map Prod.swap)) h₂

end Layout

namespace Layout

variable (u)

private theorem paid_crossed (hp : p = 2*k-1)
    (hi : old₂.Perm (range (n₂-k))) (joined : Joined p k N n₁ n₂ A B old₁ old₂ mate ps qs len)
    {es : List Edge} (he : es.Perm (ps.flatMap (draw u.outX u.outY) ++
      u.roads (shift (k-1)) ++ (qs.flatMap (draw u.inY u.inX)).map Prod.swap)) :
    (old₁.map (N - ·) ++ old₂.map Nat.succ ++ es.map gap).Perm ((range N).map Nat.succ) ∧
    (es.filter (missed u.cut)).length = 0 := by
  have hn := u.size
  have hp' := u.positive
  have hn' := u.right
  have hn'' := u.inner
  have hk : 0 < k := by omega
  have hg := shift_perm (k-1)
  rw [show Exchange.width (k-1) = p by unfold Exchange.width; omega] at hg
  have meet (i : ℕ) (hi : i ∈ range p) :=
    u.meet_edge i _ (mem_range.mp hi) (mem_range.mp (hg.subset (mem_map.mpr ⟨i,hi,rfl⟩)))
  obtain ⟨og,oc⟩ := draw_all u.outX u.outY joined.outer.toCover u.cut
    (fun z => N - (n₁-p+z)) u.outer_edge
  obtain ⟨ig,ic⟩ := draw_all u.inY u.inX joined.inner.toCover u.cut
    (fun z => Nat.succ (n₂-p+z)) u.inner_edge
  constructor
  · have total := to_gaps joined.deficits (fun {i} hm => mem_range.mpr (by
      have := mem_range.mp ((grow hk hp (by omega) joined.inner.toCover hi).subset hm)
      omega))
    have hj : (u.roads (shift (k-1))).map gap =
        (joins (n₁ + 2*A*p) p (shift (k-1))).map (N - ·) := by
      rw [roads,joins,map_map,map_map]
      exact map_congr_left (fun i hi => (meet i hi).1)
    have h := he.map gap
    rw [map_append,map_append,hj,map_map] at h
    simp only [Function.comp_def,gap_swap] at h
    rw [og,ig] at h
    refine (h.append_left _).trans (Perm.trans ?_ total)
    simp only [map_append,fees,map_map,Function.comp_def]
    rw [perm_iff_count]
    intro i
    simp only [count_append]
    omega
  · have hj : ((u.roads (shift (k-1))).filter (missed u.cut)).length = 0 := by
      apply length_eq_zero_iff.mpr
      apply filter_eq_nil_iff.mpr
      intro e hm
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hm
      simp only [(meet i hi).2]
      decide
    rw [(he.filter _).length_eq,filter_append,filter_append,length_append,length_append,
      oc,hj,filter_map,length_map]
    simp only [Function.comp_def,missed_swap,ic]

end Layout

theorem Joined.bridges_with_edges (joined : Joined p k N n₁ n₂ A B old₁ old₂ mate ps qs len)
    (u : Layout p N n₁ n₂ A B) (hp : p = 2*k-1) (hi : old₂.Perm (range (n₂-k))) :
    ∃ f mid, Bridges u old₁ old₂ mate len f mid ∧
      (∀ e ∈ ps.flatMap Path.edges, Drawn ((range p).flatMap f) (u.outX e.1,u.outY e.2)) ∧
      (∀ e ∈ qs.flatMap Path.edges, Drawn ((range p).flatMap f) (u.inY e.1,u.inX e.2)) := by
  obtain ⟨q,hq,eq⟩ := joined.outer.toCover.by_mark
  obtain ⟨w,hw,ew⟩ := joined.inner.toCover.by_mark
  have hw' := (joined.outer.perm.map w).trans hw
  rw [map_map] at hw'
  let γ := shift (k-1)
  let f := fun i => u.bridge (mate i) (γ (mate i)) (q i) (w (mate i))
  have he := u.edges hq hw' joined.outer.perm γ
  obtain ⟨paid,cross⟩ := u.paid_crossed hp hi joined he
  refine ⟨f,fun i => u.interior (q i) (w (mate i)),?_,?_,?_⟩
  rotate_left
  · intro e hm
    exact (drawn_list u.outX u.outY hm).mono (fun _ hu => he.symm.subset
      (mem_append_left _ (mem_append_left _ hu)))
  · intro e hm
    exact (drawn_list u.inY u.inX hm).swap.mono (fun _ hu => he.symm.subset
      (mem_append_right _ hu))
  refine ⟨?_,?_,?_,
    u.points hq hw' joined.outer.toCover joined.inner.toCover,paid,cross⟩
  all_goals
    intro i h
    obtain ⟨h₁,e₁⟩ := eq i h
    obtain ⟨h₂,e₂⟩ := ew (mate i) (mem_range.mp (joined.outer.perm.subset
      (mem_map.mpr ⟨i,mem_range.mpr h,rfl⟩)))
    obtain ⟨a,b⟩ := joined.outer.action _ h₁
    obtain ⟨c,d⟩ := joined.inner.action _ h₂
    rw [e₁] at a b
    rw [e₂] at c
  · have ht := (u.bridge_walk (j := γ (mate i)) a c).1
    rw [e₁,e₂] at ht
    exact ht
  · have ht := (u.bridge_walk (j := γ (mate i)) a c).2
    rw [e₁] at ht
    exact ht
  · unfold f
    rw [u.bridge_length,b,d]


#print axioms Joined.bridges_with_edges

end Cut.Join
