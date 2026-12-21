import Cut.Arrays

/-! All auxiliary entries in the rotation are small, uniformly over the
perturbations of the moving frame. -/
namespace Cut.Rotation

open List

variable {s : ℕ} {S : Pot} {z : ℕ → Pot} {K : ℤ} {es : List Edge} {X : Orders}

theorem first_small (hs : 0 < s) (hk : 10 ≤ K)
    (hz : ∀ i a, Within (K/10) (z i a)) (h : Ordered es s K S X)
    {e : Edge} (he : e ∈ es) {i : ℕ} (hi : i < s) (a : Point) :
    Within (3*K) ((turn (frame s S z) e (X e) i).first a) := by
  obtain ⟨hl,_,hx,hp⟩ := h e he
  have hn : i < (X e).length := by omega
  have hb := carry_bound hs hk hz e (X e) i (hp i hi.le)
  have hc := carry_bound hs hk hz e (X e) (i+1) (hp (i+1) hi)
  have hd := hx _ (getElem_mem hn)
  cases a <;> simp only [Line.first, advance _ _ _ _ hn] <;> try exact hc
  all_goals
    try simp only [turn, atIndex, getElem?_eq_getElem hn, Option.getD_some]
    unfold Within at *
    omega

theorem small (hs : 0 < s) (hk : 10 ≤ K) (hz : ∀ i a, Within (K/10) (z i a))
    (h : Ordered es s K S X) (e : Edge) (he : e ∈ es) (x : ℤ)
    (hx : x ∈ (outgoing s (frame s S z) X es).map (read e)) :
    Within (6*K) x := by
  obtain ⟨f,hf,rfl⟩ := mem_map.mp hx
  rcases mem_append.mp hf with h₁ | h₂
  · obtain ⟨d,hd,hf⟩ := mem_flatMap.mp h₁
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hf
    have hu := first_small hs hk hz h hd (mem_range.mp hi) (role d e.1)
    have hv := first_small hs hk hz h hd (mem_range.mp hi) (role d e.2)
    simp only [read,col,Function.comp_apply]
    unfold Within at *
    omega
  · obtain ⟨i,_,rfl⟩ := mem_map.mp h₂
    obtain ⟨hl,ht,hb,_⟩ := h e he
    have hm := bounded_sum K (X e) hb
    rw [ht,hl] at hm
    have := draft_bound hs hk hz e i hm
    unfold Within at *
    omega

/-- Only freshness and availability still need to be imposed on the outgoing
lists. The two inventories and the bounds hold for every closing perturbation. -/
theorem rotation {req : Orders} (hs : 0 < s) (hk : 10 ≤ K)
    (ho : Oriented es) (nd : es.Nodup)
    (h : ∀ e ∈ es, (req e).length = s ∧ (req e).sum = read e S ∧
      (∀ x ∈ req e, Within K x)) :
    ∃ X : Orders, Ordered es s K S X ∧ (∀ e ∈ es, (X e).Perm (req e)) ∧
    ∀ z : ℕ → Pot, z s = z 0 → (∀ i a, Within (K/10) (z i a)) →
    let F := frame s S z
    let A := outgoing s F X es
    let B := incoming s F X es
    ∀ e ∈ es, (A.map (read e)).Perm (req e ++ B.map (read e)) ∧
      (∀ x ∈ A.map (read e), Within (6*K) x) := by
  obtain ⟨X,hX,perm⟩ := order_exists h
  refine ⟨X,hX,perm,?_⟩
  intro z he hz F A B e hes
  have hw (d : Edge) (hd : d ∈ es) :
      (X d).length = s ∧ read d (F s) - read d (F 0) = (X d).sum :=
    ⟨(hX d hd).1,(frame_ends hs he S d).trans (hX d hd).2.1.symm⟩
  have H := switch_lists ho hw es (fun _ hx => hx) nd e hes
  rw [if_pos hes] at H
  exact ⟨H.trans ((perm e hes).append_right _),small hs hk hz hX e hes⟩

end Cut.Rotation

#print axioms Cut.Rotation.rotation
