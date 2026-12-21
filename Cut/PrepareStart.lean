import Cut.PrepareGrid

/-!
Initial cutoffs from the free intervals at the bottom of the three
lists. The exceptional edges delete an initial interval of d sums.
-/

namespace Cut.Opening.Prepare
open List Exchange

private theorem eq_of_order {xs ys : List ℕ}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (h : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons j ys => have := h j; simp at this
  | cons i xs ih =>
    cases ys with
    | nil => have := h i; simp at this
    | cons j ys =>
      obtain ⟨hl,ht⟩ := pairwise_cons.mp hx
      obtain ⟨hr,hu⟩ := pairwise_cons.mp hy
      have eq : i = j := by
        rcases mem_cons.mp ((h i).mp (mem_cons_self ..)) with h | hi
        · exact h
        rcases mem_cons.mp ((h j).mpr (mem_cons_self ..)) with h | hj
        · exact h.symm
        · exact False.elim (Nat.lt_asymm (hr i hi) (hl j hj))
      subst j
      congr 1
      apply ih ht hu
      intro k
      by_cases he : k = i
      · subst k
        exact iff_of_false (fun hit => Nat.lt_irrefl _ (hl _ hit))
          (fun hit => Nat.lt_irrefl _ (hr _ hit))
      · simpa [he] using h k

theorem initial_interval {xs : List ℕ} {u n : ℕ} (h : xs.Pairwise (· < ·))
    (hl : ∀ i ∈ xs, u ≤ i) (hs : interval u n ⊆ xs) :
    before (u+n) xs = n ∧ xs.take n = interval u n := by
  have pair : (interval u n).Pairwise (· < ·) := by
    unfold interval
    exact pairwise_lt_range.map (u + ·) (fun _ _ lt => Nat.add_lt_add_left lt u)
  have he : xs.filter (· < u+n) = interval u n := by
    apply eq_of_order (h.filter _) pair
    intro i
    rw [mem_filter,decide_eq_true_eq]
    exact ⟨fun k => mem_interval_iff.mpr ⟨hl _ k.1,k.2⟩,
      fun k => ⟨hs k,(mem_interval_iff.mp k).2⟩⟩
  have hn : before (u+n) xs = n := by rw [before,he,interval,length_map,length_range]
  exact ⟨hn,by simpa only [hn,he] using (before_head h (u+n)).1⟩

private theorem first_range {xs : List ℕ} {n : ℕ} (h : xs.Pairwise (· < ·))
    (hs : range n ⊆ xs) : before n xs = n ∧ xs.take n = range n := by
  have he : interval 0 n = range n := by simp [interval]
  simpa only [zero_add,he] using initial_interval (u := 0) (n := n) h
    (fun _ _ => Nat.zero_le _) (he.symm ▸ hs)

private theorem few_holes {a b e : ℕ} {xs : List ℕ} (hb : 0 < b)
    (h : ∀ i, a ≤ i → i+e < b → i ∈ xs) :
    holes xs a (b-1) ≤ e := by
  have sub : Finset.Icc a (b-1) \ xs.toFinset ⊆ Finset.Ico (b-e) b := by
    intro i hi
    obtain ⟨hi,hout⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    have hn : ¬ i+e < b := fun he => hout (mem_toFinset.mpr (h i hl he))
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have he := Finset.card_le_card sub
  rw [Nat.card_Ico] at he
  unfold holes
  omega

def first (d l : ℕ) : Cutoff :=
  let b := (2*d+1)*l*l
  let w := (2*d+1)*l
  ⟨b,b,w,w,d,0⟩

structure Start (G : Goal) (d l : ℕ) : Prop where
  x : range ((first d l).b+(first d l).l) ⊆ G.x
  y : range (first d l).b ⊆ G.y
  z : interval d (2*(first d l).b) ⊆ G.sums
  least : ∀ i ∈ G.sums, d ≤ i

namespace Start
variable {G : Goal} {d l : ℕ} (h : Start G d l) (sorted : Sorted G)
include h sorted

theorem localBounds (hl : 2 ≤ l) : (first d l).Local G := by
  let b := (2*d+1)*l*l
  let w := (2*d+1)*l
  have hw : w ≤ b := Nat.le_mul_of_pos_right _ (by omega : 0 < l)
  have hd : d+1 ≤ w :=
    le_trans (by omega : d+1 ≤ 2*d+1) (Nat.le_mul_of_pos_right _ (by omega))
  have hs : 2*w ≤ b := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left w hl
  have x : range (b+w) ⊆ G.x := h.x
  have y : range b ⊆ G.y := h.y
  have z : interval d (2*b) ⊆ G.sums := h.z
  have rx := (first_range (n := b) sorted.x (fun _ hi =>
    x (mem_range.mpr (by have := mem_range.mp hi; omega)))).1
  have ry := (first_range sorted.y y).1
  have rz : before (2*b) G.sums = 2*b-d := by
    have sub : interval d (2*b-d) ⊆ G.sums := fun _ hi => z
      (mem_interval_iff.mpr (by have := mem_interval_iff.mp hi; omega))
    have := (initial_interval sorted.z h.least sub).1
    rwa [show d+(2*b-d) = 2*b by omega] at this
  constructor
  · exact show w+d ≤ b by omega
  · exact hw
  · exact rx
  · exact few_holes (b := b) (by omega) (fun i _ hi => x (mem_range.mpr (by omega)))
  · exact few_holes (e := d) (b := b+w+d) (by omega) (fun i _ hi => x (mem_range.mpr (by omega)))
  · change Close G.y b b d
    constructor
    · rw [ry]
      exact Nat.add_le_add_left (few_holes (b := b) (by omega)
        (fun i _ hi => y (mem_range.mpr (by omega)))) _
    · rw [ry]
      exact Nat.add_le_add_left (few_holes (b := b+d) (by omega)
        (fun i lo hi => by omega)) _
  · change Close G.sums (2*b) (2*b) d
    have hz : holes G.sums (2*b) (2*b+d-1) ≤ 0 :=
      few_holes (by omega) (fun i lo hi => z (mem_interval_iff.mpr (by omega)))
    have hz' : holes G.sums (2*b-d) (2*b-1) ≤ d :=
      few_holes (by omega) (fun i lo hi => by omega)
    constructor <;> omega

theorem state (hl : 2 ≤ l) : State ((first d l).site G) (squareStart d l) []
    (squareStart d l).active := by
  have st := initial_state (d := d) (l := l) (by omega)
  have x := (first_range sorted.x h.x).2
  have y := (first_range sorted.y h.y).2
  have z := (initial_interval sorted.z h.least h.z).2
  refine ⟨x.symm,y.symm,z.symm,rfl,st.split,st.short,st.size,st.distinct,?_,
    st.movedBand,st.coreBand⟩
  change (squareStart d l).active ⊆ G.x.take ((first d l).b+(first d l).l)
  rw [x]
  exact st.sub

#print axioms state
#print axioms localBounds

end Start
end Cut.Opening.Prepare
