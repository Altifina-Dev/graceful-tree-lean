import Cut.MixMarkBands

namespace Cut.MixMark
open MixRepair Rotation List

variable {path : Bool} {K M : ℤ} {e r : Edge} {z : MixRepair.Port}

theorem cell_bound (hz : permitted path K z) (he : e ∈ edges path)
    (hr : r ∈ both (edges path)) : |cell K e z r| ≤ 8000042*K := by
  have hk : 0 ≤ K := by have := hz.2; rw [abs_eq_max_neg] at this; omega
  have b (i : Edge) (a : i ∈ edges path) : |100*K*read i shift| ≤ 1000000*K := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 100*K by omega)]
    exact (mul_le_mul_of_nonneg_left (origin_bound a) (by omega : 0 ≤ 100*K)).trans_eq (by ring)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have h := mul_le_mul ((abs_add_le ..).trans (add_le_add (b _ hz.1) hz.2))
    (scalar hr).2 (abs_nonneg _) (by omega)
  exact (add_le_add h (b _ he)).trans_eq (by ring)

theorem array (he : e ∈ edges path) (K : ℤ) (z : MixRepair.Port) :
    ((packetAt path K z).map (read e)).Perm
      ((both (edges path)).map (cell K e z)) := by
  have c : Complete (edges path) (actions path) := by
    cases path
    · exact three_complete
    exact six_complete
  have h := (c e he).map (cell K e z)
  simp only [packetAt,packet,map_map,Function.comp_def]
  simp only [read_down]
  simpa only [images,cell,map_map,Function.comp_def,Rotation.read,col,times,mul_sub] using h

theorem packet_size (path : Bool) (K : ℤ) (z : MixRepair.Port) :
    (packetAt path K z).length ≤ 12 := by
  simp only [packetAt,packet,length_map]
  cases path <;> decide

theorem column (hk : 0 < K) (fit : 10^12*K ≤ M) (he : e ∈ edges path)
    {zs : List MixRepair.Port} (nd : zs.Nodup) (valid : ∀ z ∈ zs, permitted path K z) :
    ((packets path K zs).map (read e)).Nodup ∧
      ∀ a ∈ (packets path K zs).map (read e), 10000*|a| ≤ M := by
  let f (z : MixRepair.Port) := (both (edges path)).map (cell K e z)
  have p : ((packets path K zs).map (read e)).Perm (zs.flatMap f) := by
    rw [packets,map_flatMap]
    exact Perm.flatMap_left _ fun z _ => array he K z
  constructor
  · apply p.symm.nodup
    apply nodup_flatMap.mpr
    constructor
    · intro z hz
      exact (repeated path).map_on fun r hr s hs eq =>
        (cell_unique hk (valid z hz) (valid z hz) hr hs eq).2
    exact nd.imp_of_mem fun {i j} hi hj hij v hvi hvj => by
      obtain ⟨r,hr,rfl⟩ := mem_map.mp hvi
      obtain ⟨s,hs,eq⟩ := mem_map.mp hvj
      exact hij (cell_unique hk (valid _ hi) (valid _ hj) hr hs eq.symm).1
  intro a ha
  obtain ⟨z,hz,h⟩ := mem_flatMap.mp (p.subset ha)
  obtain ⟨r,hr,rfl⟩ := mem_map.mp h
  have := cell_bound (valid _ hz) he hr
  omega

#print axioms column

end Cut.MixMark
