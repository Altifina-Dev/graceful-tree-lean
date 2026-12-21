import Cut.JoinPlacedBands

/-!
Every incidence and both ends of each exception receive a distinct
mark. All earlier ranks fit on either side of the opening, whereas
the marks need fit only on its local X side.
-/

namespace Cut.Join.Grid.Initial

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

def lastBand (s : Bool) := topBand (I.boundary s) h K (E*m)
def finalRank (s : Bool) := stop h B m E K J (I.boundary s) (if s then 0 else I.offset)
def components (s : Bool) := if s then I.d+1 else I.n

theorem sizes (s : Bool) :
    Sizes I.k (I.finalRank s) (I.components s) (I.u.U s) (I.u.V s)
      (imbalance I.side I.color I.parent s) := by
  cases s
  · exact I.outerSize
  · exact I.innerSize

def targets (Q : ℕ) (s : Bool) := (I.nextSet Q s).filter (fun y => y.1 ≠ 0)

noncomputable def lastPos (W : ℕ) (v : Ranks (Leg m)) (s : Bool) (r : Ranks (Task m))
    (y : Task m) := r (y,(I.nextPath W v s y).n)

noncomputable def predecessors (W Q : ℕ) (v : Ranks (Leg m)) (s : Bool) (r : Ranks (Task m)) :=
  (I.targets Q s).toList.map (I.lastPos W v s r)

noncomputable def markAt (W Q : ℕ) (v : Ranks (Leg m)) (s : Bool) (r : Ranks (Task m)) :=
  markRank (I.finalRank s) I.k g (I.predecessors W Q v s r)

noncomputable def lastRank (W Q : ℕ) (v : Ranks (Leg m)) (s : Bool) (r : Ranks (Task m))
    (y : Task m) := I.markAt W Q v s r (I.lastPos W v s r y)

noncomputable def lastKey (W Q : ℕ) (v : Ranks (Leg m)) (s : Bool) (r : Ranks (Task m))
    (y : Task m) := I.lastRank W Q v s r y - I.u.origin s

theorem mem_target {s : Bool} {y : Task m} : y ∈ I.targets Q s ↔ y ∈ I.nextSet Q s ∧ y.1 ≠ 0 :=
  mem_filter

theorem target_height {s : Bool} {y : Task m} (hy : y ∈ I.targets Q s)
    (v : Ranks (Leg m)) (W : ℕ) :
    (I.nextPath W v s y).joined = false ∧
    ((I.nextPath W v s y).n = h ∨ (I.nextPath W v s y).n = h+1) := by
  have hn := (I.mem_target.mp hy).2
  simp only [nextPath,if_neg hn]
  split <;> exact ⟨rfl,(extend_spec ..).1⟩

theorem target_mem {s : Bool} {y : Task m} (hy : y ∈ I.targets Q s)
    (v : Ranks (Leg m)) (r : Ranks (Task m)) (W : ℕ) :
    I.lastPos W v s r y ∈ I.predecessors W Q v s r :=
  List.mem_map_of_mem (mem_toList.mpr hy)

variable (a : Parameters p K J B E h g W Q) {s : Bool} {u v : Ranks (Leg m)} {r : Ranks (Task m)}

include a in
theorem old_space (s : Bool) :
    I.lastBand s + 5*I.k ≤ I.finalRank s ∧ I.finalRank s ≤ I.u.U s ∧
    I.lastBand s + 3*I.k ≤ I.u.V s ∧ I.lastBand s ≤ I.u.origin s := by
  have stop_bound : I.lastBand s + 5*I.k ≤ I.finalRank s :=
    (a.bands.predecessors I.lower I.upper _ _).2
  have tiny := grid_small a.bands.large a.bands.unit I.lower
  have lim := Nat.le_mul_of_pos_left m a.bands.pos
  have sz := I.sizes s
  have few := sz.few
  have width := sz.width
  have balance := sz.balance
  have := (imbalance_bound I.side I.color I.parent s).2
  unfold Layout.origin
  omega

theorem band_max {x : Task m × ℕ} (hx : x ∈ Run.jobs (I.nextSet Q s) (I.nextPath W v s)) :
    Run.index (I.nextPath W v s) K x ≤ (h+1)*K := by
  obtain ⟨hy,_,hu⟩ := Run.mem_jobs.mp hx
  by_cases hn : x.1.1 = 0
  · have hl := (mem_filter.mp hy).2
    rw [if_pos hn] at hl
    have := hl.2.1
    simp only [Run.index,Run.band,nextPath,if_pos hn,if_true] at hu ⊢
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm h]
    omega
  · have h₁ := I.target_height (I.mem_target.mpr ⟨hy,hn⟩) v W
    rw [Run.index,Run.band,h₁.1,if_neg (by decide : false ≠ true)]
    exact Nat.mul_le_mul_right _ (by omega)

include a in
theorem lastJob {y : Task m} (hy : y ∈ I.targets Q s) (v : Ranks (Leg m)) :
    (y,(I.nextPath W v s y).n) ∈ Run.jobs (I.nextSet Q s) (I.nextPath W v s) := by
  have := a.high
  have := (I.target_height hy v W).2
  have lo : 1 ≤ (I.nextPath W v s y).n := by omega
  exact Run.mem_jobs.mpr ⟨(I.mem_target.mp hy).1,lo,le_rfl⟩

namespace Banded

variable {I} (b : I.Banded W Q u v s r)
include b

theorem upper {x} (hx : x ∈ Run.jobs (I.nextSet Q s) (I.nextPath W v s)) :
    r x < I.lastBand s := by
  have n := (I.band_max hx).trans (Nat.mul_le_mul_right K
    (show h+1 ≤ h+2 by omega))
  exact (b.band x hx).2.trans_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right n 1)) _)

include a

theorem last_unique {y z} (hy : y ∈ I.targets Q s) (hz : z ∈ I.targets Q s)
    (eq : I.lastPos W v s r y = I.lastPos W v s r z) : y = z := by
  by_contra hn
  have d := b.placed.distinct _ (I.lastJob a hy v) _ (I.lastJob a hz v)
    (fun e => hn (congrArg Prod.fst e))
  unfold separated at d
  unfold lastPos at eq
  have := a.gap
  omega

theorem span {y} (hy : y ∈ I.targets Q s) :
    lowBand (I.boundary s) h K (E*m) ≤ I.lastPos W v s r y ∧
    I.lastPos W v s r y < I.lastBand s := by
  have job := I.lastJob a hy v
  obtain ⟨eq,h₁⟩ := I.target_height hy v W
  refine ⟨le_trans ?_ (b.band _ job).1,b.upper job⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  simp only [Run.index,Run.band,eq,Bool.false_eq_true,if_false]
  exact Nat.mul_le_mul_right _ (by omega)

theorem marks : Marks (I.u.U s) (I.u.V s) I.k (I.finalRank s) g (I.lastBand s)
    (I.predecessors W Q v s r) (I.markAt W Q v s r) := by
  have hd : (I.predecessors W Q v s r).Nodup :=
    (nodup_toList _).map_on (fun _ hx _ hy =>
      b.last_unique a (mem_toList.mp hx) (mem_toList.mp hy))
  have small : (I.predecessors W Q v s r).length ≤ 10*m := by
    rw [predecessors,List.length_map,length_toList]
    exact (card_filter_le _ _).trans (I.task_count _ _)
  have tiny := grid_small a.bands.large a.bands.unit I.lower
  have lim := Nat.le_mul_of_pos_left m a.bands.pos
  have hc := Nat.mul_le_mul a.wide small
  rw [show E*(10*m) = 10*(E*m) by ring] at hc
  have := a.band_gap
  refine mark (I.sizes s) (imbalance_bound I.side I.color I.parent s).2 a.size
    (by omega) (by omega) hd ?_ (a.bands.predecessors I.lower I.upper 0 _).1
      (I.old_space a s).1 (by omega)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact b.span a (mem_toList.mp hy)

#print axioms upper
#print axioms marks

end Banded

end Cut.Join.Grid.Initial
