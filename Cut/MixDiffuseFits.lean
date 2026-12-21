import Cut.MixDiffuseResult
import Cut.MixRepairRoom
import Cut.MixMarkPackets

namespace Cut.MixDiffuse

open Finset MixWeight MixRepair MixMark Rotation
open scoped Classical
noncomputable section

variable {path : Bool} {K M : ℤ}

theorem located (path : Bool) (u : Row) (i : Pos path) :
    tuple path u i ∈ u.locations path := by
  cases path
  · change Fin 2 at i
    fin_cases i <;> simp [tuple,Row.locations]
  change Fin 4 at i
  fin_cases i <;> simp [tuple,Row.locations]

theorem realization {u : Row} (hk : 0 ≤ K) (f : Pot) (e : u = realize path M f)
    (legal : u.Valid path M)
    (room : (∀ x ∈ u.locations path, 0 ≤ x ∧ x ≤ M-16*K) ∨
      (∀ x ∈ u.locations path, 16*K ≤ x ∧ x ≤ M)) :
    Fits path K.toNat (M+1) u := by
  refine ⟨by simpa using legal,?_,?_⟩
  · intro h
    simp [e,realize,h,MixRepair.gap]
  rcases room with a|a
  · left
    intro i
    have := a _ (located _ _ i)
    simp only [if_true]
    omega
  right
  intro i
  have := a _ (located _ _ i)
  simp only [Bool.false_eq_true,if_false]
  omega

theorem ordinary (hk : 100000 ≤ K) (hm : 1000*K ≤ M) {z : MixRepair.Port} {s : ℤ}
    (a : z ∈ MixRepair.tags path M) (b : s ∈ MixRepair.seeds path M K z) :
    Fits path K.toNat (M+1) (candidate path M z s) :=
  realization (by omega) (origin path M z s) rfl
    (candidate_valid hk (by omega) a b) (candidate_margin hk hm a b)

theorem centers (hm : 10^12*K ≤ M)
    {i : Edge} (hi : i ∈ edges path) {t : ℤ} (h : 10000*|t| ≤ M)
    {x : ℤ} (hx : x ∈ (decode path M i t).labels path) :
    0 ≤ x ∧ x ≤ M-16*K := by
  rw [abs_eq_max_neg] at h
  cases path <;> simp [edges,three,six] at hi
  · rcases hi with rfl|rfl|rfl <;>
      simp [decode,Asset.labels,centerA,centerX] at hx <;> omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [decode,Asset.labels,centerA,centerX,centerB,centerY] at hx <;> omega

theorem central (hk : 0 < K) (hm : 10^12*K ≤ M) (z : ↥(allPorts path K))
    {u : Row} (m : u ∈ packetRows path K M z.val) :
    Fits path K.toNat (M+1) u := by
  have good := (one_packet hk hm z).legal.valid _ m
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
  apply realization hk.le f rfl good
  left
  intro x hx
  obtain ⟨a,ma,lab⟩ := List.mem_flatMap.mp ((row_locations _ _ _).mp hx)
  rw [realize_assets] at ma
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ma
  have valid : permitted path K z.val := mem_allPorts.mp z.property
  have r := column hk hm hi (zs := [z.val]) (by simp) (by simpa using valid)
  exact centers hm hi (r.2 _ (List.mem_map_of_mem (by simpa [packets] using hf))) lab

#print axioms ordinary
#print axioms central

end
end Cut.MixDiffuse
