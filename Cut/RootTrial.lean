import Cut.RootFresh

/-!
Seven affine functions suffice at every choice. Scaling from zero
through sixty-four doublings gives a uniform bound for the trials.
-/

namespace Cut.Root.Line

open Finset

def twice (n : ℕ) : ℤ := 2*n

def good (ls : List Line) : Prop :=
  ls.length ≤ 7 ∧ (∀ x ∈ ls, regular x) ∧ ls.Pairwise apart

def separated (x y : ℤ) := ∀ i j : ℕ, i ≤ 64 → j ≤ 64 → (2:ℤ)^i*x ≠ (2:ℤ)^j*y

theorem on_twice {x y : ℕ} (h : separated (twice x) (twice y)) : Apart x y := by
  intro i j hi hj he
  apply h _ _ hi hj
  have hh : (2:ℤ)^i*x = 2^j*y := by exact_mod_cast he
  unfold twice
  linarith

theorem as_fresh {xs us : List ℕ} {ls : List Line} {t : ℤ}
    (inside : (ls.map (eval t)).Pairwise separated)
    (clear : ∀ l ∈ ls, ∀ u ∈ us, separated (eval t l) (twice u))
    (he : ls.map (eval t) = xs.map twice) : Fresh us xs := by
  rw [he,List.pairwise_map] at inside
  refine ⟨inside.imp (fun h => on_twice h),?_⟩
  intro x hx y hy
  have hm := List.mem_map_of_mem (f := twice) hx
  rw [← he] at hm
  obtain ⟨l,hl,e⟩ := List.mem_map.mp hm
  exact on_twice (e ▸ clear l hl y hy)

theorem trials (us : List ℕ) {ls : List Line} (hl : good ls) (T : Finset ℤ)
    (room : 300000*(us.length+1) < T.card) :
    ∃ t ∈ T, ∀ xs : List ℕ, ls.map (eval t) = xs.map twice → Fresh us xs := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n = 65 := ⟨65,rfl⟩
  let all := ls ++ us.map old
  have count : (nums n ls).card * (nums n all).card < T.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul (enlarge_size _ _) (enlarge_size _ _)) ?_
    have le := hl.1
    rw [hn,show all.length = ls.length+us.length by simp [all]]
    apply lt_of_le_of_lt _ room
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 65 le) le_rfl).trans (by omega)
  obtain ⟨t,ht,free⟩ :=
    Rotation.Fresh.distinct_trials T _ _ Prod.fst Prod.snd count
  have avoid {x y : Line} (hx : x ∈ ls) (hy : y ∈ all)
      (ne : ∀ i j, scale i x ≠ scale j y) : separated (eval t x) (eval t y) := by
    intro i j hi hj
    have ax := in_nums hx (show i < n by omega)
    have ay := in_nums hy (show j < n by omega)
    rw [← eval_scale,← eval_scale]
    by_cases h : (scale i x).2 = (scale j y).2
    · intro he
      apply ne i j
      refine Prod.ext ?_ h
      unfold eval at he
      rw [h] at he
      exact add_right_cancel he
    · exact free _ ax _ ay h
  refine ⟨t,ht,fun xs h => as_fresh ?_ ?_ h⟩
  · rw [List.pairwise_map]
    exact hl.2.2.imp_of_mem (fun hx hy rel =>
      avoid hx (List.mem_append_left _ hy) (scaled (hl.2.1 _ hx) (hl.2.1 _ hy) rel))
  · intro l hh u hu
    have hy : old u ∈ all := List.mem_append_right _ (List.mem_map_of_mem hu)
    have e : twice u = eval t (old u) := by simp [twice,eval,old]
    rw [e]
    apply avoid hh hy
    intro i j eq
    have h := congrArg Prod.snd eq
    have nz : l.2 ≠ 0 := by have := (hl.2.1 l hh).1; omega
    simp [scale,old,nz] at h

#print axioms trials

end Cut.Root.Line
