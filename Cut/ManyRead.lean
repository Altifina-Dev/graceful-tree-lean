import Cut.ManyComplete

/-! Recover the admissible matching as a function of natural indices.
The values on all prescribed rows are retained. -/

namespace Cut.Many
open Tiles Exchange List
noncomputable section

def indexAt (m : ℕ) (x : ℤ) := (x+m).toNat
def sumAt (m : ℕ) (x : ℤ) := (2*m-x).toNat

theorem index_perm (m : ℕ) : ((band m).toList.map (indexAt m)).Perm (range (size m)) := by
  refine (perm_ext_iff_of_nodup ?_ nodup_range).mpr ?_
  · apply (nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr
    intro x hx y hy eq
    have := Finset.mem_Icc.mp (Finset.mem_toList.mp hx)
    have := Finset.mem_Icc.mp (Finset.mem_toList.mp hy)
    unfold indexAt at eq
    omega
  intro i
  simp only [mem_map,Finset.mem_toList,band,Finset.mem_Icc,indexAt,mem_range,size]
  constructor
  · rintro ⟨x,hx,e⟩
    omega
  intro h
  exact ⟨(i:ℤ)-m,by omega,by omega⟩

theorem sum_perm (m : ℕ) :
    ((band m).toList.map (sumAt m)).Perm (interval m (size m)) := by
  refine (perm_ext_iff_of_nodup ?_ (interval_nodup _ _)).mpr ?_
  · apply (nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr
    intro x hx y hy eq
    have := Finset.mem_Icc.mp (Finset.mem_toList.mp hx)
    have := Finset.mem_Icc.mp (Finset.mem_toList.mp hy)
    unfold sumAt at eq
    omega
  intro i
  simp only [mem_map,Finset.mem_toList,band,Finset.mem_Icc,sumAt,mem_interval_iff,size]
  constructor
  · rintro ⟨x,hx,e⟩
    omega
  intro h
  exact ⟨2*(m:ℤ)-i,by omega,by omega⟩

variable {m : ℕ} {Q M : List Row}

def Retains (m : ℕ) (w : ℕ → ℕ) (M : List Row) :=
  ∀ a ∈ M, indexAt m a.x < size m ∧ (w (indexAt m a.x) : ℤ) = a.y + m

theorem extract (good : Full m Q) (keep : M ⊆ Q) :
    ∃ w, Admissible (size m) m w ∧ Retains m w M := by
  have p (c : Fin 3) : (Q.map (indexAt m ∘ col c)).Perm (range (size m)) := by
    rw [← map_map]
    exact ((good.2 c).symm.map _).trans (index_perm m)
  have s : (Q.map (sumAt m ∘ col 2)).Perm (interval m (size m)) := by
    rw [← map_map]
    exact ((good.2 2).symm.map _).trans (sum_perm m)
  have inj := inj_on_of_nodup_map ((p 0).symm.nodup nodup_range)
  have pick (i : ℕ) : ∃ j, ∀ a ∈ Q, indexAt m a.x = i → j = indexAt m a.y := by
    by_cases h : i ∈ Q.map (indexAt m ∘ col 0)
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      exact ⟨indexAt m u.y,fun a ha e => by rw [show a = u from inj ha hu e]⟩
    exact ⟨0,fun a ha e => (h (mem_map.mpr ⟨a,ha,e⟩)).elim⟩
  choose w hw using pick
  have bound (a) (ha : a ∈ Q) (i) : -(m:ℤ) ≤ col i a ∧ col i a ≤ (m:ℤ) :=
    Finset.mem_Icc.mp (Finset.mem_toList.mp ((good.2 i).symm.subset (mem_map.mpr ⟨_,ha,rfl⟩)))
  have read (a) (ha : a ∈ Q) : w (indexAt m a.x) = indexAt m a.y := hw _ _ ha rfl
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · refine ((p 0).symm.map _).trans (Perm.trans ?_ (p 1))
    rw [map_map]
    exact Perm.of_eq (map_congr_left read)
  · refine ((p 0).symm.map _).trans (Perm.trans ?_ s)
    rw [map_map]
    refine Perm.of_eq (map_congr_left ?_)
    intro a ha
    change indexAt m a.x + w (indexAt m a.x) = sumAt m a.z
    rw [read a ha]
    have x := bound a ha 0
    have y := bound a ha 1
    have z := bound a ha 2
    have b := good.1 a ha
    simp only [col] at x y z
    unfold Row.Balanced at b
    unfold indexAt sumAt
    omega
  intro a ha
  have x := bound a (keep ha) 0
  have y := bound a (keep ha) 1
  simp only [col] at x y
  rw [read a (keep ha)]
  unfold indexAt size
  omega

theorem retained {L : List Row} {f g : ℕ → ℕ}
    (a : Retains m f M) (b : Retains m g L) (eq : ∀ i < size m, f i = g i) : Agree M L := by
  intro u hu v hv e
  have h := (a u hu).2
  rw [eq _ (a _ hu).1,e,(b _ hv).2] at h
  omega

#print axioms extract
#print axioms retained
end
end Cut.Many
