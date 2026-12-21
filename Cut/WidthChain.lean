import Cut.WidthPrice

/-!
Charge the two stems of each long chain together. Their approaches
before band zero agree, as an unordered pair, with the two
approaches for a chain joined through the bands.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q D t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    {d : I.Placement W Q} {f : Price}

noncomputable def billOuter (d : I.Placement W Q) (s : Bool) (f : Price) (i : Fin m) :=
  if s then 0 else
    if i = I.cut then f I.origin (d.v ((I.cut,false),1))
    else if I.side (I.kid i) = false then piece I W Q d.u d.v i f else 0

def Within (D x y : ℕ) := x ≤ y ∧ y ≤ x+D

theorem Within.add {a b c d D E : ℕ} (h : Within D a b) (h' : Within E c d) :
    Within (D+E) (a+c) (b+d) := by
  unfold Within at *
  omega

theorem charge_sequence (s b c : Bool) (f : Price) (r : ℕ → ℕ) (n : ℕ) (sym : ∀ a b, f a b = f b a) :
    fee s f (reverseSteps (sequence b c r n)) = if b = s then run f r n else 0 := by
  rw [fee_reverse s sym,fee_sequence]
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem approach_fee (d : I.Placement W Q) (s b : Bool) (f : Price) (z : Leg m) :
    fee s f (d.approach b z) =
    if b = false ∧ s = false then run f (d.beforeRanks z) (I.depth W false z.1) else 0 := by
  cases b <;> cases s <;> simp [Initial.Placement.approach,fee_sequence]
  all_goals rfl

theorem start_fee (d : I.Placement W Q) (s : Bool) (f : Price) :
    fee s f (d.approach false (I.cut,false)) = billOuter d s f I.cut := by
  have ez : I.rank false (I.rootAt false) = I.origin := by
    rw [Initial.rank,(I.ordered false).zero _ (I.root_fixed _),Nat.add_zero]
    rfl
  rw [approach_fee]
  cases s <;> simp [Initial.Placement.beforeRanks,Initial.depth,run,Initial.Placement.anchorRanks,
    ez,billOuter]

theorem pair_fee (d : I.Placement W Q) (s : Bool) (f : Price) {i : Fin m}
    (hn : i ≠ I.cut) (hl : Q < L.len i) :
    fee s f (d.approach (I.side (I.kid i)) (i,false)) +
      fee s f (d.approach (I.side (I.kid i)) (i,true)) = billOuter d s f i := by
  rw [approach_fee,approach_fee]
  cases s <;> cases hs : I.side (I.kid i) <;>
    simp [billOuter,hn,hs,Initial.Placement.beforeRanks,Initial.depth,piece,Nat.not_le.mpr hl]

theorem across (d : I.Placement W Q) (i : Fin m) (e : Step) (he : e ∈ d.chain i) :
    e.1.side = e.2.side := by
  have seq (b c : Bool) (r : ℕ → ℕ) (n : ℕ) (w : Step)
      (hw : w ∈ sequence b c r n) : w.1.side = w.2.side := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    rfl
  have approach (s z) (w : Step) (hw : w ∈ d.approach s z) : w.1.side = w.2.side := by
    unfold Initial.Placement.approach at hw
    split at hw
    · contradiction
    · exact seq _ _ _ _ _ hw
  unfold Initial.Placement.chain at he
  dsimp only at he
  split at he
  · rw [List.mem_singleton.mp he]
    exact I.roots.same _
  split at he
  · exact seq _ _ _ _ _ he
  rcases List.mem_append.mp he with h | h
  · exact (List.mem_append.mp h).elim (approach _ _ _) (seq _ _ _ _ _)
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact (approach _ _ _ (List.mem_reverse.mp hw)).symm

variable (pr : Priced d s f D)
include pr

theorem Priced.extension {y : Task m} {b : Bool} (hy : y ∈ I.targets Q b) (c : Bool) :
    fee s f (d.extension b c y) ≤ 8*D := by
  rw [Initial.Placement.extension,fee_add,fee_sequence,fee_one]
  change (if b = s then run f (d.runRanks b y) (d.runLength b y) else 0) +
    (if b = s then f (I.lastPos W d.v b (d.r b) y) (d.endRank b y) else 0) ≤ _
  by_cases hb : b = s
  · subst b
    rw [if_pos rfl,if_pos rfl]
    have hi := pr.band y (I.mem_target.mp hy).1
    rw [length,(I.target_height hy d.v W).1,Bool.toNat_false,Nat.add_zero] at hi
    have := pr.mark y hy
    unfold Initial.Placement.runLength
    omega
  · rw [if_neg hb,if_neg hb]; omega

theorem Priced.small (i : Fin m) (hi : i ∈ I.short) :
    Within (6*D) (billOuter d s f i) (fee s f (d.directed i)) := by
  have hs := I.selected.small_chain i hi
  have hn : i ≠ I.cut := by rintro rfl; exact hs.not_ge I.selected.connection
  have hq : 1 ≤ Q := by have := d.parameters.enough; omega
  have same : fee s f (d.directed i) = fee s f (d.chain i) := by
    unfold Initial.Placement.directed
    split
    · exact fee_reverse s pr.sym (across d i)
    · rfl
  rw [same,Initial.Placement.chain]
  split
  · rename_i h
    rw [fee_one]
    have small : L.len i ≤ Q := by omega
    have ini : run f (I.shortRanks d.u i) (L.len i) =
        f (I.rank false (I.parent (I.kid i))) (I.rank false (I.kid i)) := by
      simp [run,h,Initial.shortRanks]
    cases he : I.side (I.kid i) <;> cases s <;>
      simp [Within,billOuter,hn,he,Initial.principal,I.roots.same,piece,small,ini]
    have bound (x) : b₀ I.d I.l < I.rank true x ∧ I.rank true x < b₀ I.d I.l+4*I.k :=
      ⟨(Nat.le_add_right _ _).trans_lt (I.inner.range x).1,(I.inner.range x).2⟩
    have := bound (I.parent (I.kid i))
    have := bound (I.kid i)
    have := k_small d.parameters I
    have := pr.inner rfl (I.rank true (I.parent (I.kid i))) (I.rank true (I.kid i)) (by omega)
    omega
  · rename_i ne
    split
    · rename_i h
      rw [fee_sequence]
      cases s <;> simp [Within,billOuter,hn,h.1,piece,h.2]
    · rename_i notShort
      have hy : remainder i ∈ I.nextSet Q (I.side (I.kid i)) := by
        apply I.mem_remainder.mpr
        refine ⟨hs,rfl,?_⟩
        have := L.pos i
        split <;> simp_all only [Bool.true_eq_false,false_and,not_false_eq_true,true_and] <;> omega
      have rev : ∀ e ∈ d.approach (I.side (I.kid i)) (i,true), e.1.side = e.2.side := by
        intro e he
        unfold Initial.Placement.approach at he
        split at he
        · contradiction
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; rfl
      rw [fee_add,fee_add,fee_reverse s pr.sym rev,Initial.Placement.middle,fee_sequence]
      have mid : (if I.side (I.kid i) = s then run f
          (d.runRanks (I.side (I.kid i)) (remainder i))
          (d.runLength (I.side (I.kid i)) (remainder i)+1) else 0) ≤ 6*D := by
        split
        · rename_i he
          subst s
          exact pr.band _ hy
        · omega
      have pair : fee s f (d.approach (I.side (I.kid i)) (i,false)) +
          fee s f (d.approach (I.side (I.kid i)) (i,true)) = billOuter d s f i := by
        by_cases h : I.side (I.kid i) = false
        · exact pair_fee d s f hn (Nat.lt_of_not_ge (fun e => notShort ⟨h,e⟩))
        simp [approach_fee,h,billOuter,hn]
      unfold Within
      omega

#print axioms Priced.extension
#print axioms Priced.small

omit pr in
theorem end_target (I : Initial L p K J B E h g N) {j : ℕ} (hj : j < I.n) (b : Bool) :
    I.endTask j b ∈ I.targets Q (I.side (I.endpoint j b)) := by
  apply I.mem_target.mpr
  refine ⟨I.mem_incidence.mpr ⟨I.selected.long _ hj,?_⟩,by simp [Initial.endTask,incidence]⟩
  have hl := I.selected.long _ hj
  simp only [Initial.assignedLeg]
  by_cases ne : I.name j = I.cut
  · simp [ne]
  · have := I.selected.others _ ne hl
    cases b <;> simp [Initial.endpoint,attached,ne,this.1,this.2]

theorem Priced.long {j : ℕ} (hj : j < I.n) :
    Within (16*D) (billOuter d s f (I.name j)) (fee s f (d.twigSteps j false ++ d.twigSteps j true)) := by
  let z := fun b => I.assignedLeg (I.name j) (I.endpoint j b)
  let A := fun b => fee s f (d.approach (I.side (I.endpoint j b)) (z b))
  have eq : A false + A true = billOuter d s f (I.name j) := by
    by_cases he : I.name j = I.cut
    · have h := I.selected.separated
      have root := start_fee d s f
      cases hl : I.side (some I.cut) <;> cases hr : I.side (p I.cut) <;>
        simp only [A,z,Initial.endpoint,attached,if_true,Bool.false_eq_true,if_false,he,
          Initial.assignedLeg,hl,hr,Initial.Placement.approach] at h ⊢
      all_goals first | contradiction | exact (by simpa [Initial.Placement.approach,fee] using root)
    · have hl := I.selected.long _ hj
      have large := d.parameters.long.trans_le hl
      have ne := (I.roots.edge _ he).1
      have h := pair_fee d s f he large
      have same := I.selected.toDivision.same he
      rcases orientation I.roots (I.name j) he with ⟨h₁,_⟩ | ⟨h₁,_⟩
      · change I.kid (I.name j) = some (I.name j) at h₁
        rw [add_comm]
        simpa [A,z,Initial.endpoint,attached,Initial.assignedLeg,he,h₁,ne.symm,same] using h
      · change I.kid (I.name j) = p (I.name j) at h₁
        simpa [A,z,Initial.endpoint,attached,Initial.assignedLeg,he,h₁,ne,same] using h
  have each (b : Bool) : Within (8*D) (A b) (fee s f (d.twigSteps j b)) := by
    rw [Initial.Placement.twigSteps,Initial.Placement.stem,fee_add]
    refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left ?_ _⟩
    exact pr.extension (end_target I hj b) _
  rw [fee_add,← eq,show 16*D = 8*D+8*D by omega]
  exact (each false).add (each true)

#print axioms Priced.long

theorem Priced.aux {i : Fin m} (hi : i ∈ I.extras) :
    fee s f (d.auxSteps i) ≤ 17*D := by
  have ht : i.val < I.d := (mem_filter.mp (mem_toList.mp hi)).2
  have hy (b : Bool) : extra (i,b) ∈ I.targets Q true :=
    I.mem_target.mpr ⟨I.mem_extra.mpr ⟨rfl,ht⟩,by simp [extra]⟩
  have h₁ := pr.extension (hy false) (I.exColor i)
  have h₂ := pr.extension (hy true) (I.exColor i)
  have h₃ : fee s f [(I.special i false,I.special i true)] ≤ D := by
    rw [fee_one]
    split
    · rename_i h
      apply pr.inner (show s = true from h.symm)
      obtain ⟨_,pl⟩ := I.inner.exceptions
      have := (pl.bounds _ (I.ex_mem ht)).2
      have := k_small d.parameters I
      simp only [Initial.special,Initial.exRank,if_true,Bool.false_eq_true,if_false]
      omega
    · omega
  have h : ∀ e ∈ d.extension true (I.exColor i) (extra (i,false)), e.1.side = e.2.side := by
    intro e he
    rcases List.mem_append.mp he with hz | hz
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      rfl
    · rw [List.mem_singleton.mp hz]
      rfl
  rw [Initial.Placement.auxSteps,fee_add,fee_add,fee_reverse s pr.sym h]
  omega

#print axioms Priced.aux

end Cut.Join.Grid.Width
