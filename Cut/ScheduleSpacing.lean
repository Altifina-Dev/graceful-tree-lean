import Cut.ScheduleEnds
import Cut.JoinLeaf

/-!
Pack the prescribed positions into intervals of length g. Each side
of an exceptional pair contributes at most one position per interval.
The consecutive payments at the start are outside the payment test.
-/

namespace Cut.Opening.Prepare.Schedule
open List

def Apart (d g : ℕ) (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, d ≤ x → d ≤ y → x ≠ y → x+g ≤ y ∨ y+g ≤ x

structure Spacing (d g : ℕ) (px py : List ℕ) (es : List Edge) : Prop where
  positions : ∃ A B, px ++ py ⊆ A ++ B ∧ Apart 0 g A ∧ Apart 0 g B
  payments : Apart d g (es.map Edge.payment)

variable {xs ys A B px py : List ℕ} {es : List Edge} {a b d g w n k t : ℕ}

private def inside (xs : List ℕ) (a b : ℕ) :=
  xs.toFinset.filter (fun x => a ≤ x ∧ x < b)

private theorem mem {x : ℕ} : x ∈ inside xs a b ↔ x ∈ xs ∧ a ≤ x ∧ x < b := by
  simp [inside]

private theorem split_count (hd : xs.Nodup) (le : a ≤ b) :
    before b xs = before a xs + (inside xs a b).card := by
  have eq : (xs.filter (· < b)).toFinset =
      (xs.filter (· < a)).toFinset ∪ inside xs a b := by
    ext x
    simp only [mem_toFinset,mem_filter,decide_eq_true_eq,Finset.mem_union,mem]
    by_cases h : x ∈ xs <;> simp only [h,true_and,false_and,false_or]
    omega
  have dis : Disjoint (xs.filter (· < a)).toFinset (inside xs a b) := by
    rw [Finset.disjoint_left]
    intro x h hx
    simp only [mem_toFinset,mem_filter,decide_eq_true_eq] at h
    exact h.2.not_ge (mem.mp hx).2.1
  have := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint dis,toFinset_card_of_nodup (hd.filter _),
    toFinset_card_of_nodup (hd.filter _)] at this
  exact this

private theorem capacity (sep : Apart d g xs) (pos : 0 < g) (low : d ≤ a) :
    (inside xs a b).card ≤ (b-a)/g+1 := by
  have bound : (inside xs a b).card ≤ (Finset.range ((b-a)/g+1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x-a)/g)
    · intro x hx
      have := (mem.mp hx).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    intro x hx y hy eq
    obtain ⟨px,ax,_⟩ := mem.mp hx
    obtain ⟨py,ay,_⟩ := mem.mp hy
    change (x-a)/g = (y-a)/g at eq
    have grow (u v : ℕ) (hu : a ≤ u) (hv : u+g ≤ v) : (u-a)/g+1 ≤ (v-a)/g := by
      rw [← Nat.add_div_right _ pos]
      exact Nat.div_le_div_right (by omega)
    by_contra ne
    rcases sep x px y py (low.trans ax) (low.trans ay) ne with h|h
    · have := grow x y ax h
      omega
    · have := grow y x ay h
      omega
  simpa only [Finset.card_range] using bound

private theorem pairwise_apart (h : xs.Pairwise (Cut.Join.Grid.separated g)) :
    Apart 0 g xs := by
  induction xs with
  | nil => simp [Apart]
  | cons i xs ih =>
    obtain ⟨ha,hb⟩ := pairwise_cons.mp h
    intro x hx y hy low high ne
    rcases mem_cons.mp hx with rfl | xa <;> rcases mem_cons.mp hy with rfl | ya
    · contradiction
    · exact ha _ ya
    · exact (ha _ xa).symm
    · exact ih hb _ xa _ ya low high ne

theorem of_pairwise (h : (A++B).Perm (px++py))
    (ha : A.Pairwise (Cut.Join.Grid.separated g)) (hb : B.Pairwise (Cut.Join.Grid.separated g))
    (hz : ((es.map Edge.payment).filter (fun x => decide (d ≤ x))).Pairwise
      (Cut.Join.Grid.separated g)) : Spacing d g px py es := by
  refine ⟨⟨A,B,h.symm.subset,pairwise_apart ha,pairwise_apart hb⟩,?_⟩
  intro x hx y hy lo hi ne
  exact pairwise_apart hz x (mem_filter.mpr ⟨hx,decide_eq_true lo⟩)
    y (mem_filter.mpr ⟨hy,decide_eq_true hi⟩) (Nat.zero_le _) (Nat.zero_le _) ne

private theorem two_tracks (sep : ∃ A B, xs ⊆ A ++ B ∧ Apart d g A ∧ Apart d g B)
    (hd : xs.Nodup) (pos : 0 < g) (low : d ≤ a) (le : a ≤ b) :
    before b xs ≤ before a xs + 2*((b-a)/g+1) := by
  obtain ⟨A,B,h,s,u⟩ := sep
  have sub : inside xs a b ⊆ inside A a b ∪ inside B a b := by
    intro x hx
    obtain ⟨px,conds⟩ := mem.mp hx
    rw [Finset.mem_union,mem,mem]
    exact (mem_append.mp (h px)).imp (fun e => ⟨e,conds⟩) (fun e => ⟨e,conds⟩)
  have hc := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (capacity s pos low) (capacity u pos low)))
  rw [split_count hd le]
  omega

private theorem density (hn : 0 < n) (hw : 100000*n*n ≤ w)
    (hg : 1000000*n*n ≤ g) :
    2*((8*w)/g+1) ≤ tol w n/4 := by
  have ge : 0 < 1000000*n*n := by positivity
  have lo : 100000 ≤ unit w n :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [← Nat.mul_assoc]; exact hw)
  have hi : w < n*n*(unit w n+1) := Nat.lt_mul_div_succ w (by positivity)
  have c := Nat.mul_le_mul_right (8*w/g) hg
  have d := Nat.mul_div_le (8*w) g
  have e : 100000*(8*w/g) ≤ unit w n+1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n*n by positivity)
    linarith only [c,d,hi,Nat.zero_le w]
  unfold tol
  omega

def discrepancy (px py : List ℕ) (es : List Edge) (t : ℕ) :=
  |(before t px : ℤ)-before t py| +
  |(before (2*t) (es.map Edge.payment) : ℤ)-before t px-before t py|

theorem local_balance (space : Spacing d g px py es)
    (hx : px.Nodup) (hy : py.Nodup) (hz : (es.map Edge.payment).Nodup)
    (hn : 1000000000 ≤ n) (hw : 100000*n*n ≤ w) (hg : 1000000*n*n ≤ g)
    (deep : 4*w ≤ t) (bottom : d ≤ t)
    (skew : (speed n : ℤ)*(2*discrepancy px py es t+1) ≤ w) :
    Balance px py es t w (tol w n) := by
  have pn : 0 < n := by omega
  have gp : 0 < 1000000*n*n := by positivity
  have pos : 0 < g := by omega
  have test (u v : ℕ) (xs : List ℕ) (hd : xs.Nodup)
      (h : ∃ A B, xs ⊆ A ++ B ∧ Apart v g A ∧ Apart v g B) (lo : v+4*w ≤ u) :
      Thin xs u w (tol w n/4) := by
    have := two_tracks (a := u-4*w) (b := u+4*w) h hd pos (by omega) (by omega)
    rw [show u+4*w-(u-4*w) = 8*w by omega] at this
    exact this.trans (Nat.add_le_add_left (density pn hw hg) _)
  obtain ⟨A,B,h,s,u⟩ := space.positions
  have xp : ∃ A B, px ⊆ A ++ B ∧ Apart 0 g A ∧ Apart 0 g B :=
    ⟨A,B,fun _ e => h (mem_append_left _ e),s,u⟩
  have yp : ∃ A B, py ⊆ A ++ B ∧ Apart 0 g A ∧ Apart 0 g B :=
    ⟨A,B,fun _ e => h (mem_append_right _ e),s,u⟩
  have both : discrepancy px py es t ≤ ↑(tol w n/4) := by
    let m := (discrepancy px py es t).toNat
    have e : (m : ℤ) = discrepancy px py es t :=
      Int.toNat_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [← e] at skew
    have small : speed n*(2*m+1) ≤ w := by exact_mod_cast skew
    have high : 4000*(n*n) ≤ speed n := by
      unfold speed
      linarith only [Nat.mul_le_mul_right (n*n) hn,Nat.zero_le (n*n)]
    have fit : 4000*m ≤ unit w n := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      linarith only [Nat.mul_le_mul_right m high,small,Nat.zero_le (speed n),
        Nat.zero_le (speed n*m)]
    unfold tol
    omega
  have few : before t px + 2*w ≤ t := by
    have est := two_tracks (a := 0) (b := t) xp hx pos le_rfl (Nat.zero_le _)
    have bz : before 0 px = 0 := by simp [before]
    rw [bz,Nat.sub_zero] at est
    have big : 8 ≤ g := by
      have q := Nat.mul_le_mul_right n (show 8 ≤ 1000000*n by omega)
      have := Nat.le_mul_of_pos_right 8 pn
      omega
    have lower : 8 ≤ 100000*n*n :=
      (Nat.le_mul_of_pos_right _ pn).trans (Nat.mul_le_mul_right _ (by omega))
    have cap := (Nat.mul_le_mul_right (t/g) big).trans (Nat.mul_div_le t g)
    omega
  unfold discrepancy at both
  refine ⟨test t 0 px hx xp (by omega),test t 0 py hy yp (by omega),
    test (2*t) d _ hz ⟨_,_,fun _ e => mem_append_left _ e,space.payments,
      space.payments⟩ (by omega),?_,?_,few,deep⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans both
  rw [← sub_sub]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans both

end Cut.Opening.Prepare.Schedule
