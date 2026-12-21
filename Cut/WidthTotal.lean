import Cut.WidthPlaced

/-!
Symmetric prices on pairs of ranks. This description ignores the
orientation of every chain, as needed for loss, counts and incidence.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {u v : Ranks (Leg m)} {s : Bool}
    {r : Ranks (Task m)}

abbrev Price := ℕ → ℕ → ℕ

def run (f : Price) (p : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f (p i) (p (i+1))

noncomputable def piece (I : Initial L p K J B E h g N) (W Q : ℕ)
    (u v : Ranks (Leg m)) (i : Fin m) (f : Price) :=
  if L.len i ≤ Q then run f (I.shortRanks u i) (L.len i)
  else run f (I.armRanks W u v (i,false)) (I.steps W i+1) +
       run f (I.armRanks W u v (i,true)) (I.steps W i+1)

noncomputable def startOuter (I : Initial L p K J B E h g N) (W Q : ℕ)
    (u v : Ranks (Leg m)) (f : Price) :=
  (∑ i ∈ I.outerSet, piece I W Q u v i f) + f I.origin (v ((I.cut,false),1))

noncomputable def bands (I : Initial L p K J B E h g N) (W Q : ℕ) (v : Ranks (Leg m))
    (s : Bool) (r : Ranks (Task m)) (f : Price) :=
  ∑ y ∈ I.nextSet Q s, run f (fun i => r (y,i)) (length (I.nextPath W v s y))

noncomputable def ends (I : Initial L p K J B E h g N) (W Q : ℕ) (v : Ranks (Leg m))
    (s : Bool) (r : Ranks (Task m)) (f : Price) :=
  ∑ y ∈ I.targets Q s, f (I.lastPos W v s r y) (I.lastRank W Q v s r y)

def unitSet (I : Initial L p K J B E h g N) :=
  univ.filter (fun i => i ≠ I.cut ∧ I.side (I.kid i) = true ∧ L.len i = 1)

def startInner (I : Initial L p K J B E h g N) (f : Price) :=
  (∑ i ∈ unitSet I, f (I.rank true (I.parent (I.kid i))) (I.rank true (I.kid i))) +
  (I.es.map (fun x => f (b₀ I.d I.l+x.1) (b₀ I.d I.l+x.1+x.2))).sum

noncomputable def total (I : Initial L p K J B E h g N) (W Q : ℕ) (u v : Ranks (Leg m))
    (s : Bool) (r : Ranks (Task m)) (f : Price) :=
  (if s then startInner I f else startOuter I W Q u v f) +
    bands I W Q v s r f + ends I W Q v s r f

theorem cut_le (t x y : ℕ) : cut t x y ≤ 1 := by unfold cut; split <;> omega

theorem outer_charge (I : Initial L p K J B E h g N) (W Q : ℕ) (u v : Ranks (Leg m)) (t : ℕ) :
    startOuter I W Q u v (charge t) =
      (∑ x ∈ I.children false, I.earlyLoss W Q u v t x) + charge t I.origin (v ((I.cut,false),1)) := by
  rw [startOuter]
  apply congrArg (· + _)
  unfold Initial.earlyLoss
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have ho := (mem_filter.mp hi).2
  have hx := I.mem_children.mpr ⟨ho.2,(I.kid_info ho.1).1⟩
  rw [sum_eq_single_of_mem (I.kid i) hx,if_pos rfl]
  · rfl
  · intro j _ hn
    exact if_neg (Ne.symm hn)

variable (a : Parameters p K J B E h g W Q) (b : I.Anchored W Q u v)
    (c : I.Banded W Q u v s r)
include a b

theorem outer_cuts (t : ℕ) : startOuter I W Q u v (cut t) ≤ 3*m := by
  have aux (i) (hi : i ∈ I.outerSet) : piece I W Q u v i (cut t) ≤ 2 := by
    have ho := (mem_filter.mp hi).2
    have hp := (Nat.le_add_right _ _).trans (I.childLower ho.1)
    rw [piece]
    split
    · rename_i h
      have := (b.shortPath ho h).count hp t
      rwa [Nat.sub_add_cancel (L.pos i)] at this
    · rename_i hn
      have hl := Nat.lt_of_not_ge hn
      exact Nat.add_le_add ((b.armPath a (z := (i,false)) ho hl).count hp t)
        ((b.armPath a (z := (i,true)) ho hl).count le_rfl t)
  have size := card_le_univ I.outerSet
  rw [Fintype.card_fin] at size
  have h := Finset.sum_le_sum (g := fun _ => 2) aux
  rw [sum_const,smul_eq_mul] at h
  unfold startOuter
  have := cut_le t I.origin (v ((I.cut,false),1))
  have := a.size
  omega

theorem outer_late (ht : I.top ≤ t) : startOuter I W Q u v (charge t) ≤ 3*(m*scale J h B m) := by
  have small : E*m ≤ scale J h B m :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans (step_small a)
  have aux (i) (hi : i ∈ I.outerSet) : piece I W Q u v i (charge t) ≤ 2*scale J h B m := by
    have ho := (mem_filter.mp hi).2
    have hp := (Nat.le_add_right _ _).trans (I.childLower ho.1)
    rw [piece]
    split
    · rename_i h
      have top : I.origin+I.q i ≤ t := (I.below_top a (I.kid i)).le.trans ht
      have le (j) (hj : 1 ≤ j) (hu : j ≤ L.len i-1) : I.shortRanks u i j ≤ t := by
        have hz : (i,false) ∈ I.firstRuns Q :=
          I.mem_first.mpr ⟨ho,show 2 ≤ L.len i by omega,Or.inl rfl⟩
        have mem : ((i,false),j) ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q) :=
          Run.mem_jobs.mpr ⟨hz,hj,by simpa [Initial.firstPath,h] using hu⟩
        rw [Initial.shortRanks,if_neg (by omega),if_pos (by omega)]
        exact (b.early.below _ mem).le.trans ht
      have he := (b.shortPath ho h).anchored hp top le
      rw [Nat.sub_add_cancel (L.pos i)] at he
      exact he.le.trans (Nat.zero_le _)
    · rename_i hn
      have hl := Nat.lt_of_not_ge hn
      rw [two_mul]
      exact Nat.add_le_add (((b.armPath a (z := (i,false)) ho hl).anchored hp ht).trans small)
        (((b.armPath a (z := (i,true)) ho hl).anchored le_rfl ht).trans small)
  have size := card_le_univ I.outerSet
  rw [Fintype.card_fin] at size
  have hs := Finset.sum_le_sum (g := fun _ => 2*scale J h B m) aux
  rw [sum_const,smul_eq_mul] at hs
  have hl := Nat.mul_le_mul_right (2*scale J h B m) size
  have hy := (b.band (I.cut,false) (I.mem_anchors.mpr (Or.inl rfl))).2
  have hm := Nat.le_mul_of_pos_left (scale J h B m) (show 0 < m by have := a.size; omega)
  have he : charge t I.origin (v ((I.cut,false),1)) ≤ scale J h B m := by
    have : I.origin ≤ I.top := Nat.le_add_right _ _
    unfold charge
    omega
  unfold startOuter
  rw [Nat.mul_left_comm m 2] at hl
  omega

#print axioms outer_charge
#print axioms outer_cuts
#print axioms outer_late

include c

theorem band_bounds (t : ℕ) :
    bands I W Q v s r (cut t) ≤ 30*m ∧
    bands I W Q v s r (charge t) ≤ 60*(m*scale J h B m) := by
  have cap := I.task_count s Q
  constructor
  · have le := Finset.sum_le_sum (s := I.nextSet Q s)
      (fun y hy => (band_path a b c hy).count t)
    rw [sum_const,smul_eq_mul] at le
    exact le.trans (by omega)
  · have le := Finset.sum_le_sum (s := I.nextSet Q s)
      (fun y hy => (band_path a b c hy).bound t)
    rw [sum_const,smul_eq_mul] at le
    exact le.trans ((Nat.mul_le_mul_right _ cap).trans_eq (by ring))

omit b in
theorem end_bounds (t : ℕ) :
    ends I W Q v s r (cut t) ≤ 10*m ∧
    ends I W Q v s r (charge t) ≤ 20*(m*scale J h B m) := by
  have cap : (I.targets Q s).card ≤ 10*m := (card_filter_le _ _).trans (I.task_count _ _)
  constructor
  · have le := Finset.sum_le_sum (s := I.targets Q s)
      (fun y _ => cut_le t (I.lastPos W v s r y) (I.lastRank W Q v s r y))
    rw [sum_const,smul_eq_mul,Nat.mul_one] at le
    exact le.trans cap
  · have aux (y) (hy : y ∈ I.targets Q s) :
        charge t (I.lastPos W v s r y) (I.lastRank W Q v s r y) ≤ 2*scale J h B m := by
      have := mark_step a c hy
      unfold charge
      omega
    have le := Finset.sum_le_sum aux
    rw [sum_const,smul_eq_mul] at le
    exact le.trans ((Nat.mul_le_mul_right _ cap).trans_eq (by ring))

#print axioms band_bounds
#print axioms end_bounds

end Cut.Join.Grid.Width
