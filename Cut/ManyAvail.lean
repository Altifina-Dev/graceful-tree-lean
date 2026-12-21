import Cut.ManyRepair
import Cut.ManyLift

/-! Any terminal outside the center can be covered with two entries
from unused reserve rows. High digits enforce contraction. Low
digits give more candidate pairs than previously opened rows can block. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

variable {b h r : ℕ} {R S L : List Row} {x t d : ℤ}

theorem offered (g : Grid b h R S) (lo : h < level r x) (hi : level r x ≤ b+1)
    (eq : |t| = (level r x:ℤ)) :
    ∃ y z, t+y+z = 0 ∧ |y| < |t| ∧ |z| < |t| ∧ Uses R y ∧ Uses R z := by
  obtain ⟨y,z,total,ly,lz,py,ny,pz,nz⟩ := g.supply _ lo hi
  by_cases positive : 0 ≤ t
  · rw [abs_of_nonneg positive] at eq
    exact ⟨-y,-z,by omega,by rw [abs_neg,abs_of_nonneg positive]; omega,
      by rw [abs_neg,abs_of_nonneg positive]; omega,ny,nz⟩
  rw [abs_of_neg (not_le.mp positive)] at eq
  exact ⟨y,z,by omega,by rw [abs_of_neg (not_le.mp positive)]; omega,
    by rw [abs_of_neg (not_le.mp positive)]; omega,py,pz⟩

theorem options (B : List Row) (j k : Fin 3) (y z : ℤ) (hx : d ∈ band r)
    (budget : 2*B.length ≤ r) :
    ∃ w v, w ∈ band r ∧ v ∈ band r ∧ d+w+v = 0 ∧
      put r y w ∉ B.map (col j) ∧ put r z v ∉ B.map (col k) := by
  let D := partners r d
  let E := D.filter (fun w => put r y w ∈ B.map (col j))
  let F := D.filter (fun w => put r z (-d-w) ∈ B.map (col k))
  have cap (c : Fin 3) (f : ℤ → ℤ) (inj : Function.Injective f) :
      (D.filter fun w => f w ∈ B.map (col c)).card ≤ B.length := by
    refine le_trans (card_le_card_of_injOn f (t := (B.map (col c)).toFinset)
      (fun _ hw => List.mem_toFinset.mpr (mem_filter.mp hw).2) inj.injOn) ?_
    simpa using List.toFinset_card_le (B.map (col c))
  have le : E.card ≤ B.length := cap _ _ (fun _ _ h => add_left_cancel h)
  have lf : F.card ≤ B.length :=
    cap _ _ (fun _ _ h => sub_right_inj.mp (add_left_cancel h))
  have many : r < D.card := by
    rw [mem_band,abs_le] at hx
    unfold D partners
    rw [Int.card_Icc]
    omega
  obtain ⟨w,hw,free⟩ := exists_mem_notMem_of_card_lt_card
    ((card_union_le E F).trans_lt (show E.card+F.card < D.card by omega))
  obtain ⟨hd,hv⟩ := mem_partners.mp hw
  exact ⟨w,-d-w,hd,hv,by omega,
    fun h => free (mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)),
    fun h => free (mem_union_right _ (mem_filter.mpr ⟨hw,h⟩))⟩

theorem provide (p : Partial r L) (cover : Covers L (band r)) {y w : ℤ}
    (j : Fin 3) (py : Uses R y) (sm : |y| < (level r x:ℤ)) (good : w ∈ band r) :
    ∃ a ∈ fill r R (fun _ => L), col j a = put r y w ∧ Below r a x := by
  obtain ⟨a,ha,eq,bd⟩ := py j
  obtain ⟨u,hu,ew⟩ := List.mem_map.mp ((cover j w).mp good)
  refine ⟨_,mem_fill.mpr ⟨a,ha,u,hu,rfl⟩,by rw [read,eq,ew],?_⟩
  intro c
  rw [read,put_level _ ((p.2 _ hu).2 c)]
  have l := (bd c).trans_lt sm
  rw [abs_lt] at l
  omega

theorem rich (g : Grid b h R S) (p : Partial r L) (cover : Covers L (band r)) :
    Rich r h b (fill r R (fun _ => L)) := by
  intro B budget i x lo hi
  obtain ⟨j,k,ij,ik,jk,_,_⟩ := Fibers.others i
  obtain ⟨t,d,eq,good,dx⟩ := digits r x
  obtain ⟨y,z,sum,ly,lz,py,pz⟩ := offered g lo hi eq
  obtain ⟨w,v,hw,hv,small,fy,fz⟩ := options B j k y z good budget
  obtain ⟨a,ha,ey,sa⟩ := provide p cover j py (ly.trans_eq eq) hw
  obtain ⟨d',hd,ez,sd⟩ := provide p cover k pz (lz.trans_eq eq) hv
  refine ⟨j,k,a,d',ha,hd,?_,?_,ij,ik,jk,?_,sa,sd⟩
  · exact fun h => fy (List.mem_map.mpr ⟨_,h,ey⟩)
  · exact fun h => fz (List.mem_map.mpr ⟨_,h,ez⟩)
  rw [ey,ez,dx]
  unfold put
  linear_combination (size r:ℤ)*sum + small

#print axioms rich
end
end Cut.Many
