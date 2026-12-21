import Cut.MixRepairProbe

/-!
A new pair of endpoints can have arbitrary gap. Complete it using
internal labels near 0.40M and 0.60M. Only the two internal labels
and three signed lengths have to be designated.
-/

namespace Cut.MixRepair
open Rotation List

variable {M K s a b : ℤ} {u : Row} {z : Port}

theorem internal_nd (M : ℤ) (u : Row) : (internal M u).Nodup := by
  simp [internal,atX,atY,Signed,xEdge,yEdge,first,middle,last]

theorem internal_assets (M : ℤ) (u : Row) :
    u.assets true = .anchor u.a u.b :: (internal M u).map (actual true M) := by
  simp only [internal,map_cons,map_nil,actual_signed (by decide : first ∈ lengths true),
    actual_signed (by decide : middle ∈ lengths true),
    actual_signed (by decide : last ∈ lengths true)]
  simp [Row.assets,actual,atX,atY,decode,xEdge,yEdge]

theorem internal_separate (a : Apart true u) (M : ℤ) :
    Separate true ((internal M u).map (actual true M)) := by
  have g := a.separate
  rw [internal_assets M] at g
  exact g.tail

theorem internal_injective {i j : ℤ} (hi : z ∈ internal M (anchorRow M a b i))
    (hj : z ∈ internal M (anchorRow M a b j)) : i = j := by
  obtain ⟨e,x⟩ := z
  simp [internal,Signed,atX,atY,anchorRow] at hi hj
  rcases hi with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [first,middle,last,xEdge,yEdge] at * <;> omega

theorem internal_good (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (allow : (Asset.anchor a b).Allowed true M)
    (lo : 1 ≤ s) (hi : 1000*s ≤ K) (m : z ∈ internal M (anchorRow M a b s)) :
    Good true M z := by
  have h : 10000 ≤ M := by omega
  have gs := gap_bound h
  simp only [Asset.Allowed,if_true,abs_eq_max_neg] at allow gs
  simp only [internal,mem_cons,not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · apply narrow_label (x := (anchorRow M a b s).x) h
      (.inl (by simp only [anchorRow,centerX,abs_eq_max_neg]; omega)) |>.1
  · apply narrow_label (x := (anchorRow M a b s).y) h
      (.inr (by simp only [anchorRow,centerY,abs_eq_max_neg]; omega)) |>.2
  all_goals
    apply Good.of_signed h (by decide) <;> simp only [anchorRow,abs_eq_max_neg] <;> omega

theorem internal_first (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (allow : (Asset.anchor a b).Allowed true M) (lo : 1 ≤ s) (hi : 1000*s ≤ K) :
    FirstRow true M (.anchor a b) (anchorRow M a b s) (internal M (anchorRow M a b s)) := by
  refine ⟨Perm.of_eq (internal_assets M _),internal_nd ..,?_⟩
  exact fun _ m => (internal_good hk hm allow lo hi m).2.1

theorem internal_exceptions (M a b : ℤ) :
    Except 11 (fun s => Apart true (anchorRow M a b s)) := by
  apply proper_path <;> intro i j hi hj <;> simp only [anchorRow] at hi hj <;> omega

#print axioms internal_first
#print axioms internal_injective
#print axioms internal_exceptions

end Cut.MixRepair
