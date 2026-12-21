import Mathlib.Data.List.Sort
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Dist

/-!
Numerical leaf assignments at the two large parents. A list of rows
spends the same free entries as labels and as lengths. On a symmetric
interval, either large parent can take every entry. This also supplies
the unused positions in a block assigned to smaller piles.
-/

namespace Cut.Twin
open List

structure Row where
  p : ℕ
  x : ℕ
  deriving DecidableEq, Repr

def Row.pay (r : Row) : ℕ := Nat.dist r.p r.x

def Fill (ps xs : List ℕ) : Prop :=
  ∃ rs : List Row, (rs.map Row.p).Perm ps ∧ (rs.map Row.x).Perm xs ∧
    (rs.map Row.pay).Perm xs

variable {P L k m D a b : ℕ} {ps qs xs ys : List ℕ}

theorem Fill.permute (h : Fill ps xs) (hp : ps.Perm qs) (hx : xs.Perm ys) : Fill qs ys := by
  obtain ⟨rs,u,v,w⟩ := h
  exact ⟨rs,u.trans hp,v.trans hx,w.trans hx⟩

theorem Fill.append (h : Fill ps xs) (g : Fill qs ys) : Fill (ps ++ qs) (xs ++ ys) := by
  obtain ⟨rs,u,v,w⟩ := h
  obtain ⟨ss,j,l,n⟩ := g
  refine ⟨rs ++ ss,?_⟩
  simp only [map_append]
  exact ⟨u.append j,v.append l,w.append n⟩

theorem complement (simpX : xs.Nodup) (simpY : ys.Nodup) (sub : xs ⊆ ys) :
    ∃ zs, (xs ++ zs).Perm ys := by
  refine ⟨ys.filter (fun x => !decide (x ∈ xs)),?_⟩
  have eq : xs.Perm (ys.filter (· ∈ xs)) := by
    apply (perm_ext_iff_of_nodup simpX (simpY.filter _)).mpr
    intro i
    simp
    exact fun hi => sub hi
  exact (eq.append_right _).trans (filter_append_perm (· ∈ xs) ys)

theorem complete_with {rs : List Row} (c : ℕ) (avail : xs.Nodup)
    (distinct : (rs.map Row.x).Nodup) (sub : rs.map Row.x ⊆ xs)
    (matchPay : (rs.map Row.pay).Perm ((rs.map Row.x).map (Nat.dist c)))
    (symm : (xs.map (Nat.dist c)).Perm xs) :
    Fill (rs.map Row.p ++ replicate (xs.length-rs.length) c) xs := by
  obtain ⟨zs,part⟩ := complement distinct avail sub
  have len : xs.length-rs.length = zs.length := by
    have := part.length_eq
    rw [length_append,length_map] at this
    omega
  refine ⟨rs ++ zs.map (fun x => Row.mk c x),?_,?_,?_⟩
  · simp only [map_append,map_map,Function.comp_def,map_const',len]
    exact .refl _
  · rw [map_append,map_map]
    simpa [Function.comp_def] using part
  · rw [map_append,map_map]
    have h := part.map (Nat.dist c)
    rw [map_append] at h
    exact (matchPay.append_right _).trans (h.trans symm)

theorem at_zero (xs : List ℕ) : Fill (replicate xs.length 0) xs := by
  refine ⟨xs.map (fun x => Row.mk 0 x),?_,?_,?_⟩ <;>
    simp [Function.comp_def,Row.pay,Nat.dist,map_const']

/-- The interval from L to P-L, including the midpoint for even P. -/
def band (P L : ℕ) := range' L (P+1-2*L)

/-- The k positions at each end of the band. -/
def slab (P L k : ℕ) := range' L k ++ range' (P+1-(L+k)) k

theorem mem_band {i : ℕ} : i ∈ band P L ↔ L ≤ i ∧ i+L ≤ P := by
  rw [band,mem_range'_1]
  omega

theorem mem_slab {i : ℕ} (width : 2*(L+k) ≤ P) :
    i ∈ slab P L k ↔ (L ≤ i ∧ i < L+k) ∨ (i+L ≤ P ∧ P < i+L+k) := by
  simp only [slab,mem_append,mem_range'_1]
  omega

theorem slab_distinct (width : 2*(L+k) ≤ P) : (slab P L k).Nodup := by
  refine nodup_append.mpr ⟨nodup_range',nodup_range',?_⟩
  intro i hi j hj
  rw [mem_range'_1] at hi hj
  omega

theorem split_band (width : 2*(L+k) ≤ P) :
    (slab P L k ++ band P (L+k)).Perm (band P L) := by
  have eq : L+k+(P+1-2*(L+k)) = P+1-(L+k) := by omega
  have len : k+(P+1-2*(L+k))+k = P+1-2*L := by omega
  unfold slab band
  rw [append_assoc]
  apply Perm.trans (perm_append_comm.append_left _)
  rw [← append_assoc,range'_append_1,← eq,Nat.add_assoc L k,range'_append_1,len]

private theorem reflect {zs : List ℕ} (nd : zs.Nodup) (small : ∀ i ∈ zs, i ≤ P)
    (closed : ∀ i ∈ zs, P-i ∈ zs) : (zs.map (Nat.dist P)).Perm zs := by
  have back (i : ℕ) (hi : i ∈ zs) : Nat.dist P i = P-i := by
    have := small i hi
    unfold Nat.dist
    omega
  have noDup := nd.map_on (f := Nat.dist P) (by
    intro i hi j hj e
    rw [back i hi,back j hj] at e
    have := small i hi
    have := small j hj
    omega)
  apply (perm_ext_iff_of_nodup noDup nd).mpr
  intro i
  rw [mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [back j hj]
    exact closed j hj
  · intro hi
    refine ⟨P-i,closed _ hi,?_⟩
    have := small i hi
    unfold Nat.dist
    omega

theorem band_reflect : ((band P L).map (Nat.dist P)).Perm (band P L) := by
  apply reflect (zs := band P L) nodup_range' <;> simp only [mem_band] <;> intros <;> omega

theorem slab_reflect (width : 2*(L+k) ≤ P) :
    ((slab P L k).map (Nat.dist P)).Perm (slab P L k) := by
  apply reflect (slab_distinct width) <;> simp only [mem_slab width] <;> intros <;> omega

theorem at_high {zs : List ℕ} (symm : (zs.map (Nat.dist P)).Perm zs) :
    Fill (replicate zs.length P) zs := by
  refine ⟨zs.map (fun x => Row.mk P x),?_,?_,?_⟩
  · simp [Function.comp_def,map_const']
  · simp [Function.comp_def]
  · rw [map_map]
    exact symm

/-- At least one of the two remaining counts is even. Give that
parent the corresponding end pairs, and the other the whole center. -/
theorem finish_band (ev : Even P) (width : 2*L ≤ P)
    (len : a+b = P+1-2*L) :
    Fill (replicate a 0 ++ replicate b P) (band P L) := by
  obtain ⟨v,hv⟩ := ev
  by_cases ea : a % 2 = 0
  · have wide : 2*(L+a/2) ≤ P := by omega
    have u := at_zero (slab P L (a/2))
    have w := at_high (band_reflect (P := P) (L := L+a/2))
    apply (u.append w).permute _ (split_band wide)
    simp only [slab,band,length_append,length_range',show a/2+a/2 = a by omega,
      show P+1-2*(L+a/2) = b by omega]
    exact .refl _
  · have wide : 2*(L+b/2) ≤ P := by omega
    have u := at_high (slab_reflect wide)
    have w := at_zero (band P (L+b/2))
    apply (u.append w).permute _ (split_band wide)
    simp only [slab,band,length_append,length_range',show b/2+b/2 = b by omega,
      show P+1-2*(L+b/2) = a by omega]
    exact perm_append_comm

#print axioms finish_band

end Cut.Twin
