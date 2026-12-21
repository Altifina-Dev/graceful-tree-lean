import Cut.Exchange

/-!
Admissible passes on both sides of the twelve-sum table.

Index the two initial matchings by the destination z in the new X block.
The path starts at f(z) and goes through g(z) to z. To undo the placement
at the other end, send z through g(z) to f(z) in the final two blocks.
-/

namespace Cut.Exchange

open List

/-- An interval of n natural numbers with first element b. -/
def interval (b n : ℕ) := (range n).map (b + ·)

@[simp] theorem interval_zero (n : ℕ) : interval 0 n = range n := by
  simp [interval]

theorem interval_join (b n m : ℕ) :
    interval b n ++ interval (b + n) m = interval b (n + m) := by
  simp only [interval, range_add (n := n) (m := m), map_append, map_map, Function.comp_def,
    Nat.add_assoc]

/-- The two index sums use the same interval on their own pairs of blocks. -/
structure Routing (p r : ℕ) (f g : ℕ → ℕ) : Prop where
  input : ((range p).map f).Perm (range p)
  via : ((range p).map g).Perm (range p)
  first : ((range p).map (fun z => f z + g z)).Perm (interval r p)
  second : ((range p).map (fun z => z + g z)).Perm (interval r p)

theorem cyclic_sums (a : ℕ) :
    ((range (width a)).map (fun t => t + shift a t)).Perm (interval a (width a)) := by
  refine Perm.trans (Perm.of_eq ?_) ((slot_perm a).map (a + ·))
  rw [map_map]
  exact map_congr_left (fun _ ht => shift_sum (mem_range.mp ht))

theorem cyclic_routing (a : ℕ) : Routing (width a) a id (shift a) :=
  ⟨by simp, shift_perm a, cyclic_sums a, cyclic_sums a⟩

namespace Path

/-- Add a final Y, X pair. -/
def extend (y x : ℕ) : Path → Path
  | stop z => step z y (stop x)
  | step z w q => step z w (q.extend y x)

variable (y x : ℕ) (q : Path)

@[simp] theorem first_extend : (q.extend y x).first = q.first := by
  cases q <;> rfl

@[simp] theorem last_extend : (q.extend y x).last = x := by
  induction q <;> simp [extend, last, *]

@[simp] theorem xs_extend : (q.extend y x).xs = q.xs ++ [x] := by
  induction q <;> simp [extend, xs, *]

@[simp] theorem ys_extend : (q.extend y x).ys = q.ys ++ [y] := by
  induction q <;> simp [extend, ys, *]

theorem edges_extend :
    (q.extend y x).edges = q.edges ++ [(q.last, y), (x, y)] := by
  induction q with
  | stop => rfl
  | step _ _ _ ih => simp only [extend, edges, last, first_extend, ih, cons_append]

theorem sums_extend :
    (q.extend y x).sums = q.sums ++ [q.last + y, x + y] := by
  simp [sums, edges_extend]

theorem sums_step :
    (step x y q).sums = [x + y, q.first + y] ++ q.sums := by
  rfl

theorem sums_translate (p : ℕ) :
    (q.rename (p + ·) (p + ·)).sums = q.sums.map (2 * p + ·) := by
  simp only [sums, edges_rename, map_map, Function.comp_def]
  apply map_congr_left
  intro e _
  omega

end Path

/-- The output index of q relative to the final X block after d passes. -/
def exitAt (p d : ℕ) (q : Path) := q.last - d * p

/-- Conjugate d passes by a positioning pass, followed by its inverse. -/
def wrap (p d : ℕ) (f g : ℕ → ℕ) (q : Path) : Path :=
  .step (f q.first) (g q.first)
    ((q.rename (p + ·) (p + ·)).extend
      ((d + 1) * p + g (exitAt p d q))
      ((d + 2) * p + f (exitAt p d q)))

section

variable (p d : ℕ) (f g : ℕ → ℕ) (q : Path)

@[simp] theorem first_wrap : (wrap p d f g q).first = f q.first := rfl

@[simp] theorem last_wrap :
    (wrap p d f g q).last = (d + 2) * p + f (exitAt p d q) := by
  simp only [wrap, Path.last, Path.last_extend]

@[simp] theorem length_wrap : (wrap p d f g q).edges.length = q.edges.length + 4 := by
  simp only [wrap, Path.edges, Path.edges_extend, length_cons, length_append,
    Path.length_rename, length_nil]

theorem xs_wrap :
    (wrap p d f g q).xs = [f q.first] ++ q.xs.map (p + ·) ++
      [(d + 2) * p + f (exitAt p d q)] := by
  simp only [wrap, Path.xs, Path.xs_extend, Path.xs_rename, nil_append, cons_append]

theorem ys_wrap :
    (wrap p d f g q).ys = [g q.first] ++ q.ys.map (p + ·) ++
      [(d + 1) * p + g (exitAt p d q)] := by
  simp only [wrap, Path.ys, Path.ys_extend, Path.ys_rename, nil_append, cons_append]

theorem sums_wrap (hl : d * p ≤ q.last) :
    (wrap p d f g q).sums =
      [f q.first + g q.first] ++ [p + (q.first + g q.first)] ++
      q.sums.map (2 * p + ·) ++
      [2 * (d + 1) * p + (exitAt p d q + g (exitAt p d q))] ++
      [(2 * (d + 1) + 1) * p + (f (exitAt p d q) + g (exitAt p d q))] := by
  simp only [wrap, Path.sums_step, Path.sums_extend, Path.sums_translate, Path.first_extend,
    Path.first_rename, Path.last_rename, nil_append, cons_append, append_assoc]
  have h : q.last = d * p + exitAt p d q := by unfold exitAt; omega
  rw [h, Nat.add_mul (2 * (d + 1)) 1, Nat.one_mul, Nat.mul_assoc 2, Nat.succ_mul d,
    Nat.succ_mul (d + 1), Nat.succ_mul d]
  simp only [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end

theorem Cover.exits {p r d : ℕ} {ps : List Path} (h : Cover p r d ps) :
    (ps.map (exitAt p d)).Perm (range p) := by
  simpa [exitAt, Function.comp_def] using h.ends.map (· - d * p)

theorem Cover.last_ge {p r d : ℕ} {ps : List Path} (h : Cover p r d ps)
    {q : Path} (hq : q ∈ ps) : d * p ≤ q.last := by
  obtain ⟨i, _, he⟩ := mem_map.mp (h.ends.subset (mem_map.mpr ⟨q, hq, rfl⟩))
  exact he ▸ Nat.le_add_right _ _

/-- A projection of the path list covers one given interval exactly once. -/
private def Pays (ps : List Path) (b n : ℕ) (read : Path → List ℕ) :=
  (ps.flatMap read).Perm (interval b n)

section

variable {ps : List Path} {b n c m : ℕ} {read write : Path → List ℕ}

private theorem Pays.join (h : Pays ps b n read) (k : Pays ps c m write) (hc : c = b + n) :
    Pays ps b (n + m) (fun q => read q ++ write q) := by
  subst c
  unfold Pays at *
  rw [← interval_join]
  exact (flatMap_append_perm _ _ _).symm.trans (h.append k)

private theorem Pays.add (h : Pays ps b n read) (k : ℕ) :
    Pays ps (k + b) n (fun q => (read q).map (k + ·)) := by
  unfold Pays at *
  simpa only [map_flatMap, interval, map_map, Function.comp_def, Nat.add_assoc] using
    h.map (k + ·)

private theorem pays_index {index : Path → ℕ} {f : ℕ → ℕ}
    (hi : (ps.map index).Perm (range n))
    (hf : ((range n).map f).Perm (interval b n)) :
    Pays ps b n (fun q => [f (index q)]) := by
  unfold Pays
  rw [← map_eq_flatMap]
  simpa only [map_map, Function.comp_def] using (hi.map _).trans hf

private theorem pays_zero {index : Path → ℕ} {f : ℕ → ℕ}
    (hi : (ps.map index).Perm (range n))
    (hf : ((range n).map f).Perm (range n)) :
    Pays ps 0 n (fun q => [f (index q)]) :=
  pays_index hi (show ((range n).map f).Perm (interval 0 n) by rwa [interval_zero])

end

/-- Each matching is used twice. This works for every cover of d passes,
including covers that have transferred length between paths. -/
theorem Cover.conjugate {p r d : ℕ} {ps : List Path} {f g : ℕ → ℕ}
    (h : Cover p r d ps) (route : Routing p r f g) :
    Cover p r (d + 2) (ps.map (wrap p d f g)) := by
  constructor
  · simpa only [map_map, Function.comp_def, first_wrap] using (h.starts.map f).trans route.input
  · simpa only [map_map, Function.comp_def, last_wrap] using
      ((h.exits.map f).trans route.input).map ((d + 2) * p + ·)
  · have a := pays_zero h.starts route.input
    have b : Pays ps 0 ((d + 1) * p) Path.xs := by
      unfold Pays
      rw [interval_zero]
      exact h.xs
    have c := pays_zero h.exits route.input
    have hx := (a.join (b.add p) (by omega)).join (c.add ((d + 2) * p))
      (by simp only [Nat.succ_mul]; omega)
    have he : p + (d + 1) * p + p = (d + 2 + 1) * p := by simp only [Nat.succ_mul]; omega
    simpa only [Pays, interval_zero, he, map_singleton, flatMap_map, xs_wrap] using hx
  · have a := pays_zero h.starts route.via
    have b : Pays ps 0 (d * p) Path.ys := by
      unfold Pays
      rw [interval_zero]
      exact h.ys
    have c := pays_zero h.exits route.via
    have hy := (a.join (b.add p) (by omega)).join (c.add ((d + 1) * p))
      (by simp only [Nat.succ_mul]; omega)
    have he : p + d * p + p = (d + 2) * p := by simp only [Nat.succ_mul]; omega
    simpa only [Pays, interval_zero, he, map_singleton, flatMap_map, ys_wrap] using hy
  · have a := pays_index h.starts route.first
    have b := pays_index h.starts route.second
    have c : Pays ps r (2 * d * p) Path.sums := h.sums
    have e := pays_index h.exits route.second
    have f' := pays_index h.exits route.first
    have ab := a.join (b.add p) (by omega)
    have abc := ab.join (c.add (2 * p)) (by omega)
    have abce := abc.join (e.add (2 * (d + 1) * p))
      (by rw [Nat.mul_assoc 2 d, Nat.mul_assoc 2 (d + 1), Nat.succ_mul d]; omega)
    have hs := abce.join (f'.add ((2 * (d + 1) + 1) * p))
      (by rw [Nat.succ_mul (2 * (d + 1)), Nat.mul_assoc 2 d, Nat.mul_assoc 2 (d + 1),
        Nat.succ_mul d]; omega)
    have he : p + p + 2 * d * p + p + p = 2 * (d + 2) * p := by
      rw [Nat.mul_assoc 2 d, Nat.mul_assoc 2 (d + 2), Nat.succ_mul (d + 1), Nat.succ_mul d]
      omega
    rw [flatMap_map]
    unfold Pays at hs
    rw [he] at hs
    refine Perm.trans (Perm.of_eq ?_) hs
    apply flatMap_congr
    intro q hq
    exact sums_wrap p d f g q (h.last_ge hq)

#print axioms Cover.conjugate

/-- The permutation and length gain are indexed by the original marks. -/
structure Acts (p r d : ℕ) (ps : List Path) (σ len : ℕ → ℕ) : Prop
    extends Cover p r d ps where
  perm : ((range p).map σ).Perm (range p)
  action : ∀ q ∈ ps, q.last = d * p + σ q.first ∧ q.edges.length = len q.first

theorem Cover.acts {p r d : ℕ} {ps : List Path} (h : Cover p r d ps) :
    ∃ σ len, Acts p r d ps σ len := by
  have hex : ∀ x : ℕ, ∃ q : Path, x < p → q ∈ ps ∧ q.first = x := by
    intro x
    by_cases hx : x < p
    · obtain ⟨q, hq, he⟩ := mem_map.mp (h.starts.symm.subset (mem_range.mpr hx))
      exact ⟨q, fun _ => ⟨hq, he⟩⟩
    · exact ⟨.stop x, fun hh => (hx hh).elim⟩
  let atMark := fun x => Classical.choose (hex x)
  have he : ∀ q ∈ ps, atMark q.first = q := by
    intro q hq
    have hq' := mem_range.mp (h.starts.subset (mem_map.mpr ⟨q, hq, rfl⟩))
    obtain ⟨ha, ha'⟩ := Classical.choose_spec (hex q.first) hq'
    exact inj_on_of_nodup_map (h.starts.symm.nodup nodup_range) ha hq ha'
  let σ := fun x => exitAt p d (atMark x)
  refine ⟨σ, fun x => (atMark x).edges.length, h, ?_, ?_⟩
  · refine (h.starts.symm.map σ).trans (Perm.trans (Perm.of_eq ?_) h.exits)
    rw [map_map]
    exact map_congr_left (fun q hq => congrArg (exitAt p d) (he q hq))
  · intro q hq
    simp only [σ, he q hq, exitAt]
    exact ⟨(Nat.add_sub_of_le (h.last_ge hq)).symm, trivial⟩

/-- All four passes including the two admissible placement matchings.
The identity of a path is its original mark f(i*v + t). -/
theorem fourPass {v : ℕ} {f g : ℕ → ℕ} (hv : v % 2 = 1) (pick : ℕ → Choice)
    (route : Routing (3 * v) ((3 * v - 1) / 2) f g) :
    ∃ ps σ len, Acts (3 * v) ((3 * v - 1) / 2) 4 ps σ len ∧
      ∀ t, t < v → ∀ i : Fin 3,
        σ (f (i.val * v + t)) = f (target (pick t) i * v + t) ∧
        len (f (i.val * v + t)) = gain (pick t) i + 4 := by
  obtain ⟨ps, cover, entries⟩ := twoPass hv pick
  obtain ⟨σ, len, act⟩ := (cover.conjugate route).acts
  refine ⟨_, σ, len, act, ?_⟩
  intro t ht i
  obtain ⟨q, hq, hx, hy, hl⟩ := entries t ht i
  have h := act.action _ (mem_map.mpr ⟨q, hq, rfl⟩)
  have e : exitAt (3 * v) 2 q = target (pick t) i * v + t := by
    rw [exitAt, hy, Nat.add_mul]
    omega
  rw [first_wrap, last_wrap, length_wrap, e, hx, hl] at h
  exact ⟨Nat.add_left_cancel h.1.symm, h.2.symm⟩

/-- The selected pairs and all untouched marks, in original coordinates. -/
structure Moves (v : ℕ) (f : ℕ → ℕ) (pick : ℕ → Choice) (σ len : ℕ → ℕ) : Prop where
  swap : ∀ t, t < v → pick t ≠ .keep →
    σ (f t) = f (v + t) ∧ σ (f (v + t)) = f t ∧
    len (f t) = (if pick t = .transfer then 6 else 8) ∧
    len (f (v + t)) = (if pick t = .transfer then 10 else 8)
  rest : ∀ x, x < 3 * v →
    (∀ t, t < v → pick t ≠ .keep → x ≠ f t ∧ x ≠ f (v + t)) →
    σ x = x ∧ len x = 8

theorem fourPass_moves {v : ℕ} {f g : ℕ → ℕ} (hv : v % 2 = 1) (pick : ℕ → Choice)
    (route : Routing (3 * v) ((3 * v - 1) / 2) f g) :
    ∃ ps σ len, Acts (3 * v) ((3 * v - 1) / 2) 4 ps σ len ∧ Moves v f pick σ len := by
  obtain ⟨ps, σ, len, act, slots⟩ := fourPass hv pick route
  refine ⟨ps, σ, len, act, ?_, ?_⟩
  · intro t ht hm
    have h₀ := slots t ht 0
    have h₁ := slots t ht 1
    cases e : pick t <;> simp [e, target, gain] at h₀ h₁ hm ⊢
    all_goals exact ⟨h₀.1, h₁.1, h₀.2, h₁.2⟩
  · intro x hx outside
    obtain ⟨z, hz, rfl⟩ := mem_map.mp (route.input.symm.subset (mem_range.mpr hx))
    have hz' := mem_range.mp hz
    by_cases h₀ : z < v
    · have hk : pick z = .keep := by
        by_contra hn
        exact (outside z h₀ hn).1 rfl
      simpa [hk, target, gain] using slots z h₀ 0
    by_cases h₁ : z < 2 * v
    · have ht : z - v < v := by omega
      have hk : pick (z - v) = .keep := by
        by_contra hn
        exact (outside _ ht hn).2 (congrArg f (by omega))
      simpa [hk, target, gain, show v + (z - v) = z by omega] using slots _ ht 1
    · have ht : z - 2 * v < v := by omega
      have hh := slots _ ht 2
      cases e : pick (z - 2 * v) <;>
        simpa [e, target, gain, show 2 * v + (z - 2 * v) = z by omega] using hh

/-- Without matching extension, the cyclic shift already gives all choices
on the aligned pairs t, v+t. -/
theorem aligned_moves {v : ℕ} (hv : v % 2 = 1) (pick : ℕ → Choice) :
    ∃ ps σ len, Acts (3 * v) ((3 * v - 1) / 2) 4 ps σ len ∧ Moves v id pick σ len := by
  have hr := cyclic_routing ((3 * v - 1) / 2)
  rw [show width ((3 * v - 1) / 2) = 3 * v by unfold width; omega] at hr
  exact fourPass_moves hv pick hr

#print axioms fourPass
#print axioms fourPass_moves
#print axioms aligned_moves

end Cut.Exchange
