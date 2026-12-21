import Cut.LayerBounds

/-!
Choosing intermediate marks and removing reserved edges in Section 6.
The trial positions are replaced using a local interval of free X ranks.
-/

namespace Cut.Opening
open List Exchange

private theorem trial_total {a u : ℕ} (trial : List ℕ)
    (h : ∀ i ∈ trial, u ≤ i ∧ i ≤ u+2*a) :
    trial.length*u ≤ trial.sum ∧ trial.sum ≤ trial.length*u+2*(trial.length*a) := by
  induction trial with
  | nil => simp
  | cons i trial ih =>
    have h' := ih (fun x hx => h _ (mem_cons_of_mem _ hx))
    have hi := h i (mem_cons_self ..)
    simp only [length_cons, Nat.add_mul, Nat.one_mul, sum_cons]
    omega

private theorem mark_density {free : List ℕ} {a u : ℕ} (hu : 17*a ≤ u)
    (holes' : holes free (u-13*a) (u-a) ≤ a)
    (m : ℕ) (lo : u-9*a ≤ m) (hi : m ≤ u-5*a) :
    3*(4*a)+2+2*a ≤ 2*(available free m (4*a)).card := by
  have h : Finset.Icc (m-4*a) (m+4*a) ⊆ available free m (4*a) ∪
      (Finset.Icc (u-13*a) (u-a) \ free.toFinset) := by
    intro i hi'
    rw [available, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]
    rw [Finset.mem_Icc] at hi'
    by_cases hmem : i ∈ free.toFinset
    · exact .inl ⟨hmem,by omega⟩
    · exact .inr ⟨by omega,hmem⟩
  have he := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc] at he
  unfold holes at holes'
  omega

/-- Move a trial ranks backwards, paying any excess between 7a² and
9a² exactly. All chosen ranks lie in [u−13a,u−a], before every retained
trial mark and above the resting ends. -/
theorem move_marks {xs ys zs keep trial : List ℕ} {u a excess : ℕ}
    (hu : 17*a ≤ u) (ha : 2 ≤ a) (ht : trial.length = a)
    (htr : ∀ i ∈ trial, u ≤ i ∧ i ≤ u+2*a) (hk : keep.Nodup)
    (hkeep : ∀ i ∈ keep, i < u-13*a ∨ u ≤ i)
    (holes' : holes xs (u-13*a) (u-a) ≤ a)
    (cost : 7*(a*a) ≤ excess ∧ excess ≤ 9*(a*a))
    (eq : 2*xs.sum+2*ys.sum+excess = zs.sum+(keep ++ trial).sum) :
    ∃ moved : List ℕ, moved.length = a ∧ moved ⊆ xs ∧
      (∀ i ∈ moved, u-13*a ≤ i ∧ i ≤ u-a) ∧ (keep ++ moved).Nodup ∧
      Moment xs ys zs (keep ++ moved) := by
  have t := trial_total trial htr
  rw [ht] at t
  let T := trial.sum-excess
  let m := T/a
  have hpos : 0 < a := by omega
  have hmul := Nat.mul_le_mul_left a hu
  rw [Nat.mul_left_comm a 17] at hmul
  have lo : u-9*a ≤ m := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_left_comm a 9]
    unfold T
    omega
  have hi : m ≤ u-5*a := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_sub, Nat.mul_left_comm a 5]
    unfold T
    omega
  have div : T%a + a*m = T := Nat.mod_add_div T a
  have rem := Nat.mod_lt T hpos
  obtain ⟨moved,hn,hs,hl,hz⟩ := sum_choices (m := m) (r := 4*a) (by omega) ha
    (target := T) (by omega) (by omega) (available xs m (4*a))
    (fun _ hi => (Finset.mem_filter.mp hi).2) (mark_density hu holes' m lo hi)
  have band (i : ℕ) (hi : i ∈ moved) : u-13*a ≤ i ∧ i ≤ u-a := by
    have := (Finset.mem_filter.mp (hs i hi)).2
    omega
  refine ⟨moved,hl,fun _ hi => mem_toFinset.mp (Finset.mem_filter.mp (hs _ hi)).1,
    band, hk.append hn ?_, ?_⟩
  · intro i hi hi'
    have hb := band _ hi'
    have hh := hkeep _ hi
    omega
  · unfold Moment
    rw [sum_append] at eq ⊢
    unfold T at hz
    omega

private theorem map_add_sum (ls : List ℕ) (f g : ℕ → ℕ) :
    (ls.map (fun x => f x + g x)).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    rw [map_cons, map_cons, map_cons, sum_cons, sum_cons, sum_cons, ih]
    omega

/-- A reservation joins u through f(u) to g(u). Removing its two paid
sums and both reserved vertices replaces the final mark by the resting
one in the moment equation. This equivalence works for a whole list. -/
theorem reserve_moment (xs ys sums marks resting : List ℕ) (f g : ℕ → ℕ) :
    Moment (xs ++ resting.map g) (ys ++ resting.map f)
      (sums ++ resting.map (fun u => u+f u) ++ resting.map (fun u => g u+f u))
      (marks ++ resting.map g) ↔ Moment xs ys sums (marks ++ resting) := by
  have h₁ := map_add_sum resting id f
  simp only [id_eq, map_id] at h₁
  have h₂ := map_add_sum resting g f
  simp only [Moment, sum_append, h₁, h₂]
  omega

#print axioms move_marks
#print axioms reserve_moment

end Cut.Opening
