import Cut.BalanceDepthBase
import Cut.BoundaryPhysical
import Cut.ReverseDensity

/-! The two grids of the strip, before deleting any demands. -/

namespace Cut.BalanceDepth

open ScaleHigh Boundary Reverse List

noncomputable def ground (S : ℤ) (W : ℕ) (e : Bool) :=
  (Boundary.strip S W).filter (fun x => decide (x.depth%2 = parity e))

variable {S : ℤ} {W : ℕ} {e : Bool} {x : Slot}

theorem mem_ground : x ∈ ground S W e ↔
    2*R S < x.depth ∧ x.depth < 4*W ∧ x.depth%2 = parity e := by
  simp only [ground,mem_filter,mem_strip,decide_eq_true_eq,and_assoc]

theorem ground_nodup (S : ℤ) (W : ℕ) (e : Bool) : (ground S W e).Nodup :=
  (strip_nodup _ _).filter _

theorem ground_perm (S : ℤ) (W : ℕ) :
    (ground S W false ++ ground S W true).Perm (Boundary.strip S W) := by
  have eq : ground S W true =
      (Boundary.strip S W).filter (fun x => !decide (x.depth%2 = parity false)) := by
    unfold ground
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [parity]
    omega
  rw [eq]
  exact filter_append_perm _ _

private theorem next_depth (e : Bool) {t : ℤ} (lo : 2*R S < t) (hi : t+2 < 4*W) :
    rank (ground S W e) t + 2 ≤ rank (ground S W e) (t+2) := by
  obtain ⟨d,a,b,c⟩ : ∃ d : ℤ, t < d ∧ d ≤ t+2 ∧ d%2 = parity e := by
    by_cases h : (t+1)%2 = parity e
    · exact ⟨t+1,by omega,by omega,h⟩
    exact ⟨t+2,by omega,le_rfl,by cases e <;> simp [parity] at h ⊢ <;> omega⟩
  let base := (ground S W e).filter (fun x => decide (x.depth ≤ t))
  let larger := (ground S W e).filter (fun x => decide (x.depth ≤ t+2))
  have miss (i : Bool) : (⟨i,d⟩ : Slot) ∉ base := by simp [base,a.not_ge]
  have present (i : Bool) : (⟨i,d⟩ : Slot) ∈ larger :=
    mem_filter.mpr ⟨mem_ground.mpr ⟨lo.trans a,b.trans_lt hi,c⟩,decide_eq_true b⟩
  have nd : (⟨true,d⟩ :: ⟨false,d⟩ :: base).Nodup :=
    nodup_cons.mpr ⟨by simp [miss],nodup_cons.mpr ⟨miss _,(ground_nodup _ _ _).filter _⟩⟩
  have sub : ⟨true,d⟩ :: ⟨false,d⟩ :: base ⊆ larger := by
    intro x hx
    rcases mem_cons.mp hx with rfl | m
    · exact present _
    rcases mem_cons.mp m with rfl | h
    · exact present _
    obtain ⟨g,i⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨g,decide_eq_true ((of_decide_eq_true i).trans (by omega))⟩
  exact (subperm_of_subset nd sub).length_le

theorem ground_dense (e : Bool) (n : ℕ) (t : ℤ) (lo : 2*R S < t)
    (hi : t+2*n < 4*W) :
    rank (ground S W e) t + 2*n ≤ rank (ground S W e) (t+2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc] at hi
    have a := next_depth e (S := S) (t := t+2*n) (by omega) hi
    have b := ih (by omega)
    simp only [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    omega

#print axioms ground_perm
#print axioms ground_dense

end Cut.BalanceDepth
