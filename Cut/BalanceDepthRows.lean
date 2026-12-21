import Cut.BalanceDepthBase

/-! Local and global bounds for the family of demands. -/

namespace Cut.BalanceDepth
open ScaleHigh Boundary List

def capacity (L : ℕ) := L * (L+3)

namespace Frame

variable {V : Type*} {C : Type*} {f : Frame V C} {S : ℤ} {L h : ℕ}

theorem mem_singles {x : V} {r : Row V} :
    r ∈ f.singles x ↔ r = Row.site x ∨
      (∃ u, f.old x = some u ∧ r = Row.closed x u) ∨
      (∃ u, f.task x = some u ∧ r = Row.mate x u) := by
  simp [singles,eq_comm]

theorem single_form {x : V} {r : Row V} (hr : r ∈ f.singles x) :
    ∃ i a d, r = Row.single x i a d := by
  rcases mem_singles.mp hr with rfl | ⟨u,_,rfl⟩ | ⟨u,_,rfl⟩
  · exact ⟨_,_,_,rfl⟩
  · exact ⟨_,_,_,rfl⟩
  · cases u <;> exact ⟨_,_,_,rfl⟩

theorem single_first {x : V} {r : Row V} (hr : r ∈ f.singles x) : r.first = x := by
  obtain ⟨_,_,_,rfl⟩ := single_form hr
  rfl

variable [Fintype V]

theorem mem_rows {r : Row V} :
    r ∈ f.rows ↔ r ∈ f.singles r.first ∨
      ∃ x y, (x,y) ∈ f.edges ∧ r = Row.internal x y := by
  simp only [rows,mem_append,mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,
    mem_map,Prod.exists]
  constructor
  · rintro (⟨x,hx⟩ | ⟨x,y,h,rfl⟩)
    · exact .inl (by rw [single_first hx]; exact hx)
    · exact .inr ⟨x,y,h,rfl⟩
  · rintro (h | ⟨x,y,h,rfl⟩)
    · exact .inl ⟨_,h⟩
    · exact .inr ⟨x,y,h,rfl⟩

theorem mem_internal {x y : V} (hr : Row.internal x y ∈ f.rows) : (x,y) ∈ f.edges := by
  rcases mem_rows.mp hr with h | ⟨a,b,h,e⟩
  · obtain ⟨_,_,_,e⟩ := single_form h
    contradiction
  · cases e
    exact h

omit [Fintype V] in
theorem singles_small (f : Frame V C) (x : V) : (f.singles x).length ≤ 3 := by
  cases h₁ : f.old x <;> cases h₂ : f.task x <;> simp [singles,h₁,h₂]

omit [Fintype V] in
private theorem lane_count (l : List (Row V)) : l.length =
    (l.filter (fun r => r.lane == (true,false))).length +
    (l.filter (fun r => r.lane == (true,true))).length +
    (l.filter (fun r => r.lane == (false,false))).length +
    (l.filter (fun r => r.lane == (false,true))).length := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨a,b,e⟩ : ∃ a b, r.lane = (a,b) := ⟨_,_,rfl⟩
    cases a <;> cases b <;> simp [e] <;> omega

theorem Counts.size (c : f.Counts h) : f.rows.length ≤ 8*h := by
  have eq := lane_count f.rows
  have a := c.equal false
  have b := c.equal true
  have d := c.small false
  have e := c.small true
  unfold demands at a b d e
  omega

variable [DecidableEq C]

noncomputable def localRows (f : Frame V C) (c : C) :=
  f.rows.filter (fun r => decide (f.block r.first = c))

theorem mem_local {c : C} {r : Row V} :
    r ∈ f.localRows c ↔ r ∈ f.rows ∧ f.block r.first = c := by simp [localRows]

theorem Good.clean (a : f.Good S L) (x : V) : (f.singles x).Nodup := by
  cases ht : f.task x with
  | none => cases ho : f.old x <;> simp [singles,ht,ho,Row.site,Row.closed]
  | some t =>
    have va := a.valid x t ht
    have ap := a.apart x t ht
    cases ho : f.old x with
    | none =>
      cases t <;> simp [Task.Good,Task.depth,Task.isInput,Row.site,Row.mate,singles,ht,ho]
        at va ⊢
      omega
    | some u =>
      obtain ⟨b,j⟩ := u
      cases b <;> cases t <;>
        simp [Task.Good,Task.depth,Task.isInput,Task.endpoint,Row.site,Row.closed,Row.mate,
          singles,ht,ho] at ap va ⊢ <;> omega

theorem Good.nodup (a : f.Good S L) : f.rows.Nodup := by
  apply nodup_append.mpr
  refine ⟨nodup_flatMap.mpr ⟨fun x _ => a.clean x,?_⟩,a.unique.map_on ?_,?_⟩
  · apply (Finset.nodup_toList _).imp
    intro x y ne r hr hy
    exact ne ((single_first hr).symm.trans (single_first hy))
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e
    cases e
    rfl
  · rintro r hr _ hm rfl
    obtain ⟨_,_,h⟩ := mem_flatMap.mp hr
    obtain ⟨_,_,_,rfl⟩ := single_form h
    obtain ⟨_,_,e⟩ := mem_map.mp hm
    contradiction

private theorem flat_bound {α β : Type*} (l : List α) (g : α → List β)
    {k : ℕ} (a : ∀ x, (g x).length ≤ k) :
    (l.flatMap g).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [flatMap_cons,length_append,length_cons,add_mul,one_mul]
    have := a x
    omega

theorem Good.local_size (a : f.Good S L) (c : C) :
    (f.localRows c).length ≤ capacity L := by
  let vs := (Finset.univ.filter (fun x => f.block x = c)).toList
  have bound : vs.length ≤ L := by simpa [vs] using a.bounded c
  let g (x : V) := f.singles x ++ vs.map (Row.internal x)
  have size (x : V) : (g x).length ≤ L+3 := by
    have := f.singles_small x
    unfold g
    rw [length_append,length_map]
    omega
  suffices sub : f.localRows c ⊆ vs.flatMap g by
    exact (subperm_of_subset (a.nodup.filter _) sub).length_le.trans
      ((flat_bound vs g size).trans (Nat.mul_le_mul_right _ bound))
  intro r hr
  obtain ⟨m,e⟩ := mem_local.mp hr
  have mv : r.first ∈ vs := by simp [vs,e]
  refine mem_flatMap.mpr ⟨r.first,mv,mem_append.mpr ?_⟩
  rcases mem_rows.mp m with h | ⟨x,y,h,rfl⟩
  · exact .inl h
  · have eq := (a.inside x y h).1
    change f.block x = c at e
    exact .inr (mem_map.mpr ⟨y,by simp [vs,← eq,e],rfl⟩)

#print axioms Good.nodup
#print axioms Good.local_size
#print axioms Counts.size

end Frame
end Cut.BalanceDepth
