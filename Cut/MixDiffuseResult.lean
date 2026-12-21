import Cut.MixDiffuseLoads

/-!
The resulting signed weight has the required test against every
function of one position or of one successive difference. The
ordinary rows and the packet rows now carry the same coefficient.
-/

namespace Cut.MixDiffuse

open Finset MixWeight MixRepair MixMark
open scoped Classical
noncomputable section

variable {path : Bool} {X : Type*} {d : ℕ} [Fintype X] (p : Store path X d)
    {K : ℕ} {H : ℤ} {B α : ℝ}

structure Fits (path : Bool) (K : ℕ) (H : ℤ) (u : Row) : Prop where
  legal : u.Valid path (H-1)
  gap : path → u.b-u.a = MixRepair.gap (H-1)
  room : Room H K true (tuple path u) ∨ Room H K false (tuple path u)

def reserve (α : ℝ) (z : Tuple path → ℝ) : Reserve path where
  ordinary := allRows p
  packet := []
  θ := α
  ψ := 0
  w := z

theorem row_measure (α : ℝ) (z : Tuple path → ℝ) (f : Row → ℝ) :
    (reserve p α z).rows f = α * ((allRows p).map f).sum := by
  simp [Reserve.rows,reserve]

theorem corrected (fit : ∀ i r, r ∈ p.rows i → Fits path K H r)
    (pos : 0 ≤ α) (b : 0 ≤ B)
    (limit : α * ((d:ℝ)*12) ≤ B * amount path K) :
    ∃ z, (reserve p α z).Valid H (131072*B) := by
  have good (r) (m : r ∈ allRows p) : Fits path K H r := by
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp m
    exact fit _ _ e
  have room (x) (hx : x ∈ (allRows p).map (tuple path)) :
      Room H K true x ∨ Room H K false x := by
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp hx
    exact (good _ m).room
  obtain ⟨z,small,val⟩ := smooth_list _ pos room (enough p α pos) b limit
  refine ⟨z,pos,le_rfl,?_,?_,fun x _ => small x,?_,?_⟩
  · intro r hr
    exact (good r (by simpa [reserve] using hr)).legal
  · intro h r hr
    exact (good r (by simpa [reserve] using hr)).gap h
  · intro i f
    rw [row_measure]
    simpa only [form,AddMonoidHom.coe_mk,ZeroHom.coe_mk,if_true,
      List.map_map,Function.comp_def] using val i i (.inl rfl) f
  intro i j h f
  have ne : i ≠ j := by intro e; subst i; omega
  rw [row_measure]
  simpa only [form,AddMonoidHom.coe_mk,ZeroHom.coe_mk,if_neg ne,
    List.map_map,Function.comp_def] using val i j (.inr h) f

#print axioms corrected

end
end Cut.MixDiffuse
