import Cut.BalanceDepthPlace
import Cut.ReverseRanks

/-!
Compare two cumulative counts directly. The bins allowing a depth at
most u and those allowing a depth above t overlap in at most two bins
when u ≤ t + 4w. No approximation of a real-valued rank is needed.
-/

namespace Cut.BalanceDepth
open Finset Reverse

variable {V : Type*} {C : Type*} {S : ℤ} {L h j w μ W : ℕ}

private def front (j w : ℕ) (u : ℤ) := univ.filter (fun i : Fin j => 4*(w : ℤ)*i.val < u)
private def back (j w : ℕ) (t : ℤ) :=
  univ.filter (fun i : Fin j => t < 4*(w : ℤ)*(i.val+1 : ℤ))

private theorem overlap (j w : ℕ) (u t : ℤ) (e : u ≤ t + 4*w) :
    (front j w u).card + (back j w t).card ≤ j + 2 := by
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add (by simpa using card_le_univ (front j w u ∪ back j w t))
  let s := front j w u ∩ back j w t
  have cmp (i : Fin j) (hi : i ∈ s) (k : Fin j) (hk : k ∈ s) : i.val < k.val+2 := by
    have a := (mem_filter.mp (mem_inter.mp hi).1).2
    have d := (mem_filter.mp (mem_inter.mp hk).2).2
    by_contra! h
    have v : (k.val : ℤ)+2 ≤ i.val := by omega
    have := mul_le_mul_of_nonneg_left v (by omega : 0 ≤ 4*(w : ℤ))
    rw [mul_add,mul_one] at d
    rw [mul_add] at this
    omega
  suffices s.card ≤ (range 2).card by simpa only [card_range] using this
  apply card_le_card_of_injOn (fun i => i.val%2)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  intro i hi k hk d
  have := cmp i hi k hk
  have := cmp k hk i hi
  change i.val%2 = k.val%2 at d
  apply Fin.ext
  omega

private theorem portion {α : Type*} {s z : Finset α} (d : α → Fin j) {B : ℕ}
    (b : ∀ i, j * (s.filter (fun r => d r = i)).card ≤ B)
    (q : Finset (Fin j)) (sub : z ⊆ s) (m : ∀ r ∈ z, d r ∈ q) :
    j * z.card ≤ q.card * B := by
  rw [card_eq_sum_card_fiberwise (f := d) (t := q) m,mul_sum]
  have h := sum_le_card_nsmul q (fun i => j * (z.filter (fun r => d r = i)).card) B
    (fun i _ => (Nat.mul_le_mul_left j (card_le_card (filter_subset_filter _ sub))).trans (b i))
  rwa [nsmul_eq_mul,Nat.cast_id] at h

private theorem estimate (p : Params S L h j w μ W) {n a d y : ℕ}
    (size : n ≤ 2*h) (total : d + y = n)
    (z : j * (a+d) ≤ (j+2)*(n + roundoff L j)) : a ≤ y + μ/100 := by
  have g := p.many
  have k := Nat.mul_le_mul_left j p.rounding
  have m : roundoff L j ≤ j*roundoff L j := Nat.le_mul_of_pos_left _ p.pos
  have v : a*100 ≤ y*100 + μ := by
    apply Nat.le_of_mul_le_mul_left _ p.pos
    have eq := congrArg (fun q => j*q) total
    dsimp only at eq
    nlinarith only [size,g,k,m,z,eq]
  by_cases e : a ≤ y
  · omega
  have : a-y ≤ μ/100 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  omega

namespace Frame

variable [DecidableEq V] [Fintype V] [DecidableEq C] {f : Frame V C} {b : C → Fin j}
  {t : V → ℤ}

private def initial (rs : List (Row V)) (t : V → ℤ) (u : ℤ) :=
  rs.toFinset.filter (fun r => (r.entry t).depth ≤ u)

omit [Fintype V] in
private theorem initial_card {rs : List (Row V)} (n : rs.Nodup) (t : V → ℤ) (u : ℤ) :
    (initial rs t u).card = rank (rs.map (Row.entry t)) u := by
  rw [rank,List.filter_map,List.length_map,← List.toFinset_card_of_nodup (n.filter _),
    List.toFinset_filter]
  simp [initial]

theorem Layout.compare (a : f.Layout S L w W b t) (u : f.Good S L)
    (p : Params S L h j w μ W) {l k : Lane}
    (len : (f.demands l).length = (f.demands k).length) (size : (f.demands l).length ≤ 2*h)
    (z y : ℤ) (short : z ≤ y + 4*w) :
    rank (f.used t l) z ≤ rank (f.used t k) y + μ/100 := by
  let A := initial (f.demands l) t z
  let B := (f.demands k).toFinset \ initial (f.demands k) t y
  have asub : A ⊆ (f.demands l).toFinset := filter_subset _ _
  have bsub : B ⊆ (f.demands k).toFinset := sdiff_subset
  have pre : j*A.card ≤ (front j w z).card * ((f.demands l).length + roundoff L j) := by
    apply portion _ (a.spread l) _ asub
    intro r hr
    obtain ⟨m,e⟩ := mem_filter.mp hr
    have d := (List.mem_filter.mp (List.mem_toFinset.mp m)).1
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (a.located r d).1 e⟩
  have post : j*B.card ≤ (back j w y).card * ((f.demands k).length + roundoff L j) := by
    apply portion _ (a.spread k) _ bsub
    intro r hr
    obtain ⟨m,e⟩ := mem_sdiff.mp hr
    have d := (List.mem_filter.mp (List.mem_toFinset.mp m)).1
    have high : y < (r.entry t).depth :=
      lt_of_not_ge (fun q => e (mem_filter.mpr ⟨m,q⟩))
    exact mem_filter.mpr ⟨mem_univ _,high.trans (a.located r d).2⟩
  have nd (l : Lane) : (f.demands l).Nodup := u.nodup.filter _
  unfold used
  rw [← initial_card (nd l),← initial_card (nd k)]
  apply estimate p size (d := B.card)
  · rw [len,← List.toFinset_card_of_nodup (nd k)]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← len] at post
  rw [mul_add]
  apply (Nat.add_le_add pre post).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (overlap _ _ _ _ short)

#print axioms Layout.compare

end Frame
end Cut.BalanceDepth
