import Cut.WidthExceptions

/-!
Explicit width estimates for the actual lists of any placement of
the two openings. The only extra size assumptions concern the early
part of the outer opening.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)

theorem mark_target {x : ℕ} (hx : x ∈ (d.used s).marks) :
    ∃ y ∈ I.targets Q s, x = d.endRank s y := by
  simp only [Initial.Placement.used,Initial.Placement.markIndices] at hx
  rcases List.mem_append.mp hx with hx | hlate
  · obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hx
    have aux (b : Bool) (hb : x ∈ (if I.side (I.endpoint j b) = s then
        [d.endRank s (I.endTask j b)] else [])) : ∃ y ∈ I.targets Q s, x = d.endRank s y := by
      split at hb
      · rename_i eq
        subst s
        exact ⟨_,end_target I (List.mem_range.mp hj) b,List.mem_singleton.mp hb⟩
      · contradiction
    exact (List.mem_append.mp hx).elim (aux false) (aux true)
  · split at hlate
    · rename_i hs
      subst s
      obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hlate
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_,Initial.Placement.extra_target hi false,rfl⟩
      · exact ⟨_,Initial.Placement.extra_target hi true,List.mem_singleton.mp hx⟩
    · contradiction

theorem mark_number (s : Bool) : (d.used s).marks.length ≤ 3*m := by
  have hn := I.selected.split.length_eq
  rw [List.length_append,List.length_map,List.length_range,List.length_finRange] at hn
  let ys := fun j b => if I.side (I.endpoint j b) = s then [d.endRank s (I.endTask j b)] else []
  have count (xs : List ℕ) (h : ∀ j ∈ xs, j < I.n) :
      (xs.flatMap (fun j => ys j false ++ ys j true)).length ≤
        (if s then 1 else 2)*xs.length := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      obtain ⟨hj,hxs⟩ := List.forall_mem_cons.mp h
      rw [List.flatMap_cons,List.length_append,List.length_append,List.length_cons,Nat.mul_succ]
      have h' := ih hxs
      have ne : I.side (some (I.name j)) = true → I.side (p (I.name j)) ≠ true := by
        by_cases eq : I.name j = I.cut
        · rw [eq]
          exact fun a b => I.selected.separated (a.trans b.symm)
        · have := (I.selected.others _ eq (I.selected.long _ hj)).1
          simp [this]
      have localBound : (ys j false).length + (ys j true).length ≤ (if s then 1 else 2) := by
        simp only [ys,Initial.endpoint,attached,Bool.false_eq_true,if_false,if_true]
        cases s <;> simp only [if_true,Bool.false_eq_true,if_false] <;> split_ifs
        all_goals simp only [List.length_nil,List.length_singleton]
        all_goals first | omega | exact (ne (by assumption) (by assumption)).elim
      omega
  have c := count (List.range I.n) (fun _ hx => List.mem_range.mp hx)
  rw [List.length_range] at c
  have last (xs : List (Fin m)) :
      (xs.flatMap (fun i => [d.endRank true (extra (i,false)),
        d.endRank true (extra (i,true))])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,show (i :: xs).length = xs.length+1 by rfl,Nat.mul_succ]
      exact Nat.add_comm _ _
  have small := I.inner.copies.small
  change ((List.range I.n).flatMap (fun j => ys j false ++ ys j true) ++
      (if s then I.extras.flatMap (fun i =>
        [d.endRank true (extra (i,false)),d.endRank true (extra (i,true))]) else [])).length ≤ _
  rw [List.length_append]
  split
  · rw [last,I.extras_count]
    split at c <;> omega
  · rw [List.length_nil]
    split at c <;> omega

theorem mark_lag {x : ℕ} (hx : x ∈ (d.used s).marks) :
    I.lastBand s ≤ x ∧ I.finalRank s ≤ x+scale J h B m := by
  obtain ⟨y,hy,rfl⟩ := mark_target d hx
  have hs := (d.bands s).marks d.parameters
  have hm := I.target_mem hy d.v (d.r s) W
  have high := (hs.lag _ hm).2
  have le := (hs.fresh _ hm).1
  have := (I.old_space d.parameters s).2.1
  have := k_small d.parameters I
  unfold Initial.Placement.endRank Initial.lastRank
  omega

def Late (I : Initial L p K J B E h g N) (s : Bool) (t : ℕ) :=
  if s then b₀ I.d I.l ≤ t else I.top ≤ t

include d in
theorem late_rank (h₀ : Late I s t) (x : Principal m) :
    I.rank s x ≤ t+scale J h B m := by
  cases s
  · have ht : I.top ≤ t := h₀
    exact (I.below_top d.parameters x).le.trans (ht.trans (Nat.le_add_right _ _))
  · have ht : b₀ I.d I.l ≤ t := h₀
    have := k_small d.parameters I
    have : I.rank true x < b₀ I.d I.l + 4*I.k := (I.inner.range x).2
    omega

theorem late_special (h₀ : Late I s t) (x j : ℕ)
    (he : Opening.Edge.exception x j ∈ (d.used s).edges) :
    x+j+1 ≤ t+scale J h B m := by
  have hm := (except_list d s).subset (List.mem_filter.mpr ⟨he,rfl⟩)
  split at hm
  · rename_i h
    subst s
    have ht : b₀ I.d I.l ≤ t := h₀
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hm
    obtain ⟨_,pl⟩ := I.inner.exceptions
    have := (pl.bounds _ he).2
    have := (pl.lengths_pos he).1
    have := k_small d.parameters I
    cases eq
    omega
  · contradiction

theorem ready_late (h₀ : Late I s t) (ht : t ≤ I.finalRank s) :
    |Opening.Prepare.measured (d.used s).x (d.used s).y (d.used s).edges t - (I.k:ℤ)*I.k| ≤
      1024*((m:ℤ)*scale J h B m) := by
  have hk := k_small d.parameters I
  have hm := m_small d.parameters I
  exact late_width ((paths d).degree s) d.parameters.size (by omega) (by omega)
    (late_rank d h₀) (mark_number d s) (fun _ hx => ht.trans (mark_lag d hx).2)
    (count_special d s) (late_special d h₀) (exact_moment d s)
    ((paths d).late_bound (fun hs => by subst s; exact h₀))

theorem ready_early (hw : 12582912 ≤ W) (hh : 2048*B ≤ h)
    (ht : h*h ≤ t) (hu : t ≤ I.top) :
    let a := t-I.origin
    let z := Opening.Prepare.measured (d.used false).x (d.used false).y (d.used false).edges t
    1048576*↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a ≤ 2097152*↑(B*B:ℕ)*z ∧
    ↑(B*B:ℕ)*z ≤ 4*(↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a) := by
  obtain ⟨_,hr,eq⟩ := (paths d).early_bound hu
  have pos := d.parameters.bands.large_unit
  have := d.parameters.bands.large
  have high (i) (hi : i ∈ (d.used false).marks) : I.top ≤ i := by
    exact (Nat.le_add_right _ _).trans (mark_lag d hi).1
  exact early_width ((paths d).degree false) high (outer_cross d) hw (by omega) hh ht hu
    (d.anchors.control d.parameters hu) hr eq

#print axioms mark_number
#print axioms ready_early
#print axioms ready_late

end Cut.Join.Grid.Width
