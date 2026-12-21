import Cut.TwinBlock

/-!
For offset p in a sorted list assign L+i+p and P-(L+i).
A high parent exchanges its two labels as lengths. A low parent
exchanges their reflections. The other entries in this block
therefore belong to zero and P respectively.
-/

namespace Cut.Twin
open List

def parent (P : ℕ) (high : Bool) (p : ℕ) := if high then P+p else p
def filler (P : ℕ) (high : Bool) := if high then 0 else P

def requests (P : ℕ) (high : Bool) (ps : List ℕ) :=
  ps.map (parent P high) ++ ps.map (parent P high)

variable {P L D a : ℕ} {ps : List ℕ}

private theorem scatter (high : Bool) (order : ps.Pairwise (· ≤ ·))
    (bounds : ∀ p ∈ ps, a ≤ p ∧ p ≤ D) (wide : 2*(L+(ps.length+D)) ≤ P) :
    ∃ rs : List Row, (rs.map Row.p).Perm (requests P high ps) ∧
      (rs.map Row.pay).Perm ((rs.map Row.x).map (Nat.dist (filler P high))) ∧
      (rs.map Row.x).Nodup ∧ ∀ x ∈ rs.map Row.x,
        (L+a ≤ x ∧ x < L+(ps.length+D)) ∨ (x+L ≤ P ∧ P < x+L+ps.length) := by
  induction ps generalizing L a with
  | nil => exact ⟨[],.nil,.nil,nodup_nil,by simp⟩
  | cons p ps ih =>
    rw [length_cons] at wide
    obtain ⟨le,tail⟩ := pairwise_cons.mp order
    obtain ⟨low,up⟩ := bounds p mem_cons_self
    obtain ⟨rs,req,pay,clean,zone⟩ := ih (L := L+1) (a := p) tail
      (fun q hq => ⟨le q hq,(bounds q (mem_cons_of_mem _ hq)).2⟩) (by omega)
    let u : Row := ⟨parent P high p,L+p⟩
    let v : Row := ⟨parent P high p,P-L⟩
    have swap : u.pay = Nat.dist (filler P high) v.x ∧
        v.pay = Nat.dist (filler P high) u.x := by
      cases high <;> simp only [u,v,Row.pay,parent,filler,Bool.false_eq_true,
        if_false,if_true,Nat.dist] <;> omega
    refine ⟨u :: v :: rs,?_,?_,?_,?_⟩
    · rw [perm_iff_count]
      intro p'
      have c := perm_iff_count.mp req p'
      simp only [u,v,requests,map_cons,count_cons,count_append] at c ⊢
      omega
    · simp only [map_cons,swap.1,swap.2]
      exact (Perm.swap _ _ _).trans (pay.cons _ |>.cons _)
    · simp only [u,v,map_cons,nodup_cons,mem_cons]
      refine ⟨?_,?_,clean⟩
      · rintro (eq | hit)
        · omega
        · have := zone _ hit
          omega
      · intro hit
        have := zone _ hit
        omega
    · simp only [u,v,map_cons,length_cons,mem_cons]
      intro x hx
      rcases hx with rfl | rfl | hit
      · omega
      · omega
      · have := zone _ hit
        omega

/-- Sorting costs no freedom in the requests, which are specified
up to a permutation. Reserve D extra slots in each half. -/
theorem fill_slab (high : Bool) (bounds : ∀ p ∈ ps, 1 ≤ p ∧ p ≤ D)
    (wide : 2*(L+(ps.length+D)) ≤ P) :
    Fill (requests P high ps ++ replicate (2*D) (filler P high))
      (slab P L (ps.length+D)) := by
  let sorted := ps.mergeSort (· ≤ ·)
  have perm : sorted.Perm ps := mergeSort_perm _ _
  have ordered : sorted.Pairwise (· ≤ ·) := sorted_mergeSort' (· ≤ ·) ps
  have bound : ∀ p ∈ sorted, 1 ≤ p ∧ p ≤ D :=
    fun p hp => bounds p (perm.subset hp)
  have len := perm.length_eq
  obtain ⟨rs,req,pay,clean,zone⟩ := scatter (L := L) (P := P) high ordered bound (by omega)
  have sub : rs.map Row.x ⊆ slab P L (ps.length+D) := by
    intro x hx
    have := zone x hx
    rw [mem_slab wide]
    omega
  have symm : ((slab P L (ps.length+D)).map (Nat.dist (filler P high))).Perm
      (slab P L (ps.length+D)) := by
    cases high
    · exact slab_reflect wide
    · have eq : Nat.dist (filler P true) = id := by funext x; simp [filler,Nat.dist]
      simp [eq]
  have cost : (slab P L (ps.length+D)).length-rs.length = 2*D := by
    have cnt := req.length_eq
    simp only [requests,length_append,length_map] at cnt
    simp only [slab,length_append,length_range']
    omega
  have h := complete_with (filler P high) (slab_distinct wide) clean sub pay symm
  rw [cost] at h
  have use := perm.map (parent P high)
  exact h.permute ((req.trans (use.append use)).append_right _) (.refl _)

#print axioms fill_slab

end Cut.Twin
