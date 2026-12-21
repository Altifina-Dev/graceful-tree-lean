import Cut.WidthCounts
import Cut.JoinAnchorWidth

/-!
Before the outer anchor band all possible small ranks and payments
already occur in the two lists used for exclusions. Counting these
lists allows one to reserve sums even for subdivided skeleton edges.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t a b d : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {u v : Ranks (Leg m)}

theorem before_add (xs ys : List ℕ) (t : ℕ) :
    before t (xs ++ ys) = before t xs + before t ys := by
  rw [before,List.filter_append,List.length_append]
  rfl

theorem before_subset {xs ys : List ℕ} (nd : xs.Nodup)
    (sub : ∀ i ∈ xs, i < t → i ∈ ys) : before t xs ≤ before t ys := by
  unfold before
  apply List.Subperm.length_le
  apply (nd.filter _).subperm
  intro i hi
  obtain ⟨hi,lt⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨sub _ hi (of_decide_eq_true lt),lt⟩

theorem before_indices {α : Type*} {S A : Finset α} {f : α → ℕ}
    (inside : ∀ x ∈ S, f x < t → x ∈ A) : before t (S.toList.map f) ≤ A.card := by
  rw [before,List.filter_map,List.length_map,← length_toList A]
  apply List.Subperm.length_le
  apply ((nodup_toList _).filter _).subperm
  intro x hx
  obtain ⟨hx,lt⟩ := List.mem_filter.mp hx
  exact mem_toList.mpr (inside x (mem_toList.mp hx) (of_decide_eq_true lt))

theorem double_div (hd : 0 < d) (le : a ≤ 2*b) : a/d < 2*(b/d+1) := by
  have large := Nat.lt_mul_div_succ b hd
  rw [Nat.div_lt_iff_lt_mul hd,Nat.mul_assoc 2,Nat.mul_comm (b/d+1)]
  omega

def front (I : Initial L p K J B E h g N) (Q t : ℕ) :=
  (I.firstRuns Q).filter (fun z => I.q z.1 ≤ 2*(t-I.origin))

def gauge (I : Initial L p K J B E h g N) (t : ℕ) := (t-I.origin)/(B*B)+1

def level (b : Bool) (t : ℕ) := if b then 2*t else t

variable (a₀ : Parameters p K J B E h g W Q)
include a₀

theorem front_count (I : Initial L p K J B E h g N) (t : ℕ) :
    (front I Q t).card ≤ 4*gauge I t := by
  let f := fun j => (I.firstRuns Q).filter (fun z => I.q z.1/(B*B) = j)
  let A := range (2*gauge I t)
  have sub : front I Q t ⊆ A.biUnion f := by
    intro z hz
    obtain ⟨hz,le⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (double_div (Initial.positive_unit a₀) le),
      mem_filter.mpr ⟨hz,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ j ∈ A, (f j).card := card_biUnion_le
    _ ≤ ∑ _ ∈ A, 2 := Finset.sum_le_sum (fun j _ => I.two_runs a₀ j)
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]; omega

theorem reserved_count (I : Initial L p K J B E h g N) (b : Bool) (t : ℕ) :
    before (level b t) (I.reserved false b) ≤ 3*gauge I t := by
  have hd := Initial.positive_unit a₀
  let xs := (I.reserved false b).filter (· < level b t)
  have hp : xs.Pairwise (separated (B*B)) := (I.reserved_order false b).filter _
  have bound : ∀ x ∈ xs, level b I.origin ≤ x ∧ x ≤ level b I.origin + 2*(t-I.origin) := by
    intro x hx
    obtain ⟨hx,lt⟩ := List.mem_filter.mp hx
    have low : level b I.origin ≤ x := I.lower_reserved false b x hx
    have := of_decide_eq_true lt
    exact ⟨low,by unfold level at *; split_ifs at * <;> omega⟩
  have h₁ := packed hp hd bound
  have le : xs.length ≤ (2*(t-I.origin)+B*B)/(B*B) := by
    rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm]
    exact h₁
  rw [Nat.add_div_right _ hd] at le
  have := double_div (a := 2*(t-I.origin)) (b := t-I.origin) hd le_rfl
  change xs.length ≤ 3*((t-I.origin)/(B*B)+1)
  omega

#print axioms front_count
#print axioms reserved_count

variable (anch : I.Anchored W Q u v)
include anch

omit a₀ in
theorem early_rank {z : Leg m} (hz : z ∈ I.firstRuns Q) {i : ℕ}
    (hi : i ≤ (I.firstPath W Q z).n + (I.firstPath W Q z).joined.toNat) :
    I.origin ≤ u (z,i) ∧ (1 ≤ i → I.origin+I.q z.1 ≤ u (z,i)) := by
  by_cases zero : i = 0
  · subst i
    rw [anch.early.positioned.start z hz]
    exact ⟨Nat.le_add_right _ _,by omega⟩
  suffices le : I.origin+I.q z.1 ≤ u (z,i) by exact ⟨by omega,fun _ => le⟩
  by_cases small : i ≤ (I.firstPath W Q z).n
  · have mem : (z,i) ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q) :=
      Run.mem_jobs.mpr ⟨hz,by dsimp [Run.inside]; omega⟩
    have : I.q z.1 < u (z,i)-I.origin := (anch.early.window _ mem).2.above
    omega
  have joined : (I.firstPath W Q z).joined = true := by
    cases he : (I.firstPath W Q z).joined
    · simp [he] at hi
      omega
    · rfl
  rw [joined,Bool.toNat_true] at hi
  rw [show i = (I.firstPath W Q z).n+1 by omega,anch.early.positioned.finish z hz joined]
  exact le_rfl

theorem early_added (t : ℕ) (b : Bool) :
    before (level b t) (Run.added (I.firstRuns Q) (I.firstPath W Q) u b) ≤
      (Q+1)*(front I Q t).card := by
  cases b
  · have num := Run.count (A := front I Q t) (f := I.firstPath W Q) (Q := Q+1)
      (fun z hz => (I.firstWindows a₀).width z (mem_filter.mp hz).1 |>.trans (Nat.le_succ _))
    apply le_trans _ num
    apply before_indices
    intro x hx hit
    obtain ⟨hz,hl,hu⟩ := Run.mem_jobs.mp hx
    have le := (early_rank anch hz (i := x.2) (hu.trans (Nat.le_add_right _ _))).2 hl
    change u (x.1,x.2) < t at hit
    exact Run.mem_jobs.mpr ⟨mem_filter.mpr ⟨hz,by omega⟩,hl,hu⟩
  · have num : (Run.bills (front I Q t) (I.firstPath W Q)).card ≤ (Q+1)*(front I Q t).card := by
      apply Run.count
      intro z hz
      have := (I.firstWindows a₀).width z (mem_filter.mp hz).1
      have := Bool.toNat_le (I.firstPath W Q z).joined
      unfold Run.extended
      dsimp only
      omega
    apply le_trans _ num
    apply before_indices
    intro x hx hit
    obtain ⟨hz,hl,hu⟩ := Run.mem_bills.mp hx
    have le := (early_rank anch hz hu).2 hl
    have low := (early_rank anch hz (i := x.2-1) (by omega)).1
    change u (x.1,x.2-1)+u (x.1,x.2) < 2*t at hit
    exact Run.mem_bills.mpr ⟨mem_filter.mpr ⟨hz,by omega⟩,hl,hu⟩

#print axioms early_rank
#print axioms early_added

theorem anchor_added (ht : t ≤ I.top) (b : Bool) :
    before (level b t) (Run.added (I.anchors Q) (I.anchorRun W u) v b) ≤
      (front I Q t).card+1 := by
  let A := insert (I.cut,false) (front I Q t)
  have size := card_insert_le (I.cut,false) (front I Q t)
  have aux (f : Leg m → Run) (h : ∀ z, (f z).n = 1) :
      (Run.jobs A f).card ≤ (front I Q t).card + 1 := by
    refine (Run.count (Q := 1) (fun z _ => (h z).le)).trans ?_
    rw [one_mul]
    exact size
  cases b
  · apply le_trans _ (aux (I.anchorRun W u) (fun _ => rfl))
    apply before_indices
    rintro ⟨z,i⟩ hx hit
    obtain ⟨hz,hl,hu⟩ := Run.mem_jobs.mp hx
    change 1 ≤ i at hl
    change i ≤ 1 at hu
    change v (z,i) < t at hit
    rw [show i = 1 by omega] at hit
    have := (anch.band z hz).1
    omega
  · apply le_trans _ (aux (fun z => (I.anchorRun W u z).extended) (fun _ => rfl))
    apply before_indices
    rintro ⟨z,i⟩ hx hit
    obtain ⟨hz,hl,hu⟩ := Run.mem_bills.mp hx
    change 1 ≤ i at hl
    change i ≤ 1 at hu
    change v (z,i-1)+v (z,i) < 2*t at hit
    have ei : i = 1 := by omega
    subst i
    refine Run.mem_jobs.mpr ⟨?_,hl,hu⟩
    change z ∈ A
    rcases I.mem_anchors.mp hz with rfl | ⟨ho,hu'⟩
    · exact mem_insert_self ..
    have := (anch.band z hz).1
    rw [show 1-1 = 0 by rfl,anch.placed.start z hz,Initial.anchorRun,if_neg ho.1] at hit
    change u (z,I.steps W z.1)+v (z,1) < 2*t at hit
    have job := I.last_job a₀ ho hu'
    have hz' := (Run.mem_jobs.mp job).1
    have low : I.q z.1 < u (z,I.steps W z.1) - I.origin := (anch.early.window _ job).2.above
    exact mem_insert_of_mem (mem_filter.mpr ⟨hz',by omega⟩)

theorem anchor_before (ht : t ≤ I.top) (b : Bool) :
    before (level b t) (I.afterAnchor W Q u v b) ≤ 16*Q*gauge I t := by
  rw [Initial.afterAnchor,Run.updated,before_add,Initial.afterEarly,Run.updated,before_add]
  have h₁ := reserved_count a₀ I b t
  have h₂ := (early_added a₀ anch t b).trans (Nat.mul_le_mul_left _ (front_count a₀ I t))
  have h₃ := (anchor_added a₀ anch ht b).trans (Nat.add_le_add_right (front_count a₀ I t) 1)
  have h₄ : 1 ≤ gauge I t := Nat.succ_pos _
  have hq : 1 ≤ Q := by have := a₀.enough; omega
  have h₅ := Nat.le_mul_of_pos_left (gauge I t) hq
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem early_counts {px py : List ℕ} {es : List Opening.Edge}
    (ht : t ≤ I.top) (hx : px.Nodup) (hy : py.Nodup) (hz : (es.map Opening.Edge.payment).Nodup)
    (sub : ∀ i ∈ px ++ py, i < t → i ∈ I.afterAnchor W Q u v false)
    (sums : ∀ z ∈ es.map Opening.Edge.payment, z < 2*t → z ∈ I.afterAnchor W Q u v true) :
    |(before t px:ℤ)-before t py| +
      |(before (2*t) (es.map Opening.Edge.payment):ℤ)-before t px-before t py| ≤
       ↑(200*Q*gauge I t : ℕ) := by
  have hi := anchor_before a₀ anch ht false
  have he := anchor_before a₀ anch ht true
  have h₁ := (before_subset hx (t := t) (fun i hi => sub i (List.mem_append_left _ hi))).trans hi
  have h₂ := (before_subset hy (t := t) (fun i hi => sub i (List.mem_append_right _ hi))).trans hi
  have h₃ := (before_subset hz sums).trans he
  rw [Nat.mul_assoc 16] at h₁ h₂ h₃
  rw [Nat.mul_assoc 200,Nat.cast_mul,Nat.cast_ofNat]
  rw [show 200*(↑(Q*gauge I t) : ℤ) = 100*(↑(Q*gauge I t) : ℤ)+100*↑(Q*gauge I t) by ring]
  apply add_le_add <;> rw [abs_le] <;> omega

#print axioms anchor_before
#print axioms early_counts

end Cut.Join.Grid.Width
