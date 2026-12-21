import Cut.RootShallow

/-!
Select downward paths from an already exposed part. A counterexample
of minimum depth gives exactly the desired number of new vertices.
-/

namespace Cut.Root

open G57 List

variable {V : Type*}

def Follows (p : V → V) : V → List V → Prop
  | _, [] => True
  | v, x :: xs => p x = v ∧ Follows p x xs

def ascent (p : V → V) (x : V) : ℕ → List V
  | 0 => []
  | n+1 => ascent p (p x) n ++ [x]

theorem length_ascent (p : V → V) (x : V) (n : ℕ) : (ascent p x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [ascent,ih]

theorem mem_ascent {p : V → V} {x y : V} {n : ℕ} (h : y ∈ ascent p x n) :
    ∃ i < n, p^[i] x = y := by
  induction n generalizing x with
  | zero => simp [ascent] at h
  | succ n ih =>
    rcases mem_append.mp h with e | e
    · obtain ⟨i,hi,he⟩ := ih e
      exact ⟨i+1,by omega,by rw [Function.iterate_succ_apply]; exact he⟩
    · exact ⟨0,by omega,(mem_singleton.mp e).symm⟩

theorem follows_up (p : V → V) (x : V) (n : ℕ) {ys : List V} (h : Follows p x ys) :
    Follows p (p^[n] x) (ascent p x n ++ ys) := by
  induction n generalizing x ys with
  | zero => exact h
  | succ n ih =>
    rw [ascent,append_assoc,Function.iterate_succ_apply]
    exact ih (p x) ⟨rfl,h⟩

variable (R : Rooting V) {xs ys : List V}

theorem follows_child {x : V} (h : Follows R.parent x xs) (out : R.root ∉ xs) :
    ∀ y ∈ xs, R.depth x < R.depth y := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [Follows] at h
    have ne := (not_or.mp (mt mem_cons.mpr out)).1
    have fall := R.fall y (Ne.symm ne)
    rw [h.1] at fall
    exact forall_mem_cons.mpr ⟨fall,fun z hz =>
      fall.trans (ih h.2 (not_or.mp (mt mem_cons.mpr out)).2 z hz)⟩

theorem follows_nodup {x : V} (h : Follows R.parent x xs) (out : R.root ∉ xs) : xs.Nodup := by
  induction xs generalizing x with
  | nil => exact nodup_nil
  | cons y ys ih =>
    rw [Follows] at h
    have hn := (not_or.mp (mt mem_cons.mpr out)).2
    exact nodup_cons.mpr ⟨fun he => (follows_child R h.2 hn y he).false,ih h.2 hn⟩

structure Exposed (xs : List V) : Prop where
  nd : xs.Nodup
  exclude : R.root ∉ xs
  starts : ∀ x, x ≠ R.root → R.parent x = R.root → x ∈ xs

structure Adds (xs : List V) (x : V) (ys : List V) : Prop where
  start : x ∈ xs
  arc : Follows R.parent x ys
  outside : R.root ∉ ys
  clear : ∀ y ∈ ys, y ∉ xs

variable {R} {x : V}

theorem Adds.grow (h : Adds R xs x ys) (e : Exposed R xs) : Exposed R (xs ++ ys) := by
  refine ⟨nodup_append.mpr ⟨e.nd,follows_nodup R h.arc h.outside,?_⟩,
    by simp [e.exclude,h.outside],fun y ne eq => mem_append_left _ (e.starts _ ne eq)⟩
  exact fun _ hx _ hy he => h.clear _ hy (he ▸ hx)

theorem Exposed.step [Fintype V] (e : Exposed R xs) {n : ℕ} (h : ¬ short R xs n) :
    ∃ x ys, Adds R xs x ys ∧ ys.length = n+1 := by
  classical
  let bad (x : V) := ∀ i ≤ n, R.parent^[i] x ≠ R.root ∧ R.parent^[i] x ∉ xs
  have some : ∃ x, bad x := by
    by_contra hn
    apply h
    intro x
    by_contra h'
    exact hn ⟨x,fun i hi => not_or.mp (fun he => h' ⟨i,hi,he⟩)⟩
  let S := Finset.univ.filter bad
  have mem (x) : x ∈ S ↔ bad x := by simp [S]
  have ne : S.Nonempty := some.imp (fun x hx => (mem x).mpr hx)
  obtain ⟨v,hv,min⟩ := Finset.exists_min_image S R.depth ne
  have b := (mem v).mp hv
  have top : R.parent^[n+1] v ∈ xs := by
    by_contra hx
    have hh : R.parent^[n+1] v ≠ R.root := by
      rw [Function.iterate_succ_apply']
      exact fun he => (b _ le_rfl).2 (e.starts _ (b _ le_rfl).1 he)
    have hm : bad (R.parent v) := by
      intro i hi
      rw [← Function.iterate_succ_apply R.parent i v]
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · exact ⟨hh,hx⟩
      · exact b _ lt
    exact (R.fall v (b 0 (Nat.zero_le n)).1).not_ge (min _ ((mem _).mpr hm))
  refine ⟨_,ascent R.parent v (n+1),⟨top,?_,?_,?_⟩,length_ascent ..⟩
  · simpa using follows_up R.parent v (n+1) (ys := []) trivial
  · intro hm
    obtain ⟨i,hi,he⟩ := mem_ascent hm
    exact (b i (by omega)).1 he
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_ascent hy
    exact (b i (by omega)).2

#print axioms Exposed.step

end Cut.Root
