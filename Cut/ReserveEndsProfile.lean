import Cut.ReserveEnds

/-!
Derive the four supplies for resting ends from the prescribed lists.
At F, the local balance test deals with three intervals. Around F
on the payment list we instead use separation, since that interval
may be far from the tested interval around 2F.
-/

namespace Cut.Opening.Prepare.Rest
open List Exchange Schedule

private theorem lost {freeList used all ps : List ℕ} {a b : ℕ}
    (part : (freeList ++ used).Perm all) (sub : used ⊆ ps)
    (inside : ∀ i, a ≤ i → i ≤ b → i ∈ all) :
    ∀ i ∈ Finset.Icc a b \ freeList.toFinset, a ≤ i ∧ i ≤ b ∧ i ∈ ps := by
  intro i hi
  obtain ⟨hit,out⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hit
  have h := mem_append.mp (part.symm.subset (inside i lo up))
  exact ⟨lo,up,sub (h.resolve_left (fun h => out (mem_toFinset.mpr h)))⟩

private theorem local_holes {freeList used all ps : List ℕ} {a b e : ℕ}
    (part : (freeList ++ used).Perm all) (sub : used ⊆ ps) (nd : ps.Nodup)
    (inside : ∀ i, a ≤ i → i ≤ b → i ∈ all)
    (count : before (b+1) ps ≤ before a ps + e) :
    holes freeList a b ≤ e := by
  by_cases order : a ≤ b+1
  case neg =>
    have empty : Finset.Icc a b = ∅ := by
      ext i
      simp only [Finset.mem_Icc,Finset.notMem_empty,iff_false]
      omega
    simp [holes,empty]
  let L := (ps.filter (· < a)).toFinset
  let H := (ps.filter (· < b+1)).toFinset
  have hL : L.card = before a ps := toFinset_card_of_nodup (nd.filter _)
  have hH : H.card = before (b+1) ps := toFinset_card_of_nodup (nd.filter _)
  have le : Finset.Icc a b \ freeList.toFinset ∪ L ⊆ H := by
    intro i hi
    simp only [H,mem_toFinset,mem_filter,decide_eq_true_eq]
    rcases Finset.mem_union.mp hi with hit | hl
    · obtain ⟨_,lt,hp⟩ := lost part sub inside i hit
      exact ⟨hp,by omega⟩
    · simp only [L,mem_toFinset,mem_filter,decide_eq_true_eq] at hl
      exact ⟨hl.1,by omega⟩
  have dis : Disjoint (Finset.Icc a b \ freeList.toFinset) L := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    have := (lost part sub inside i hi).1
    simp only [L,mem_toFinset,mem_filter,decide_eq_true_eq] at h
    omega
  have size := Finset.card_le_card le
  rw [Finset.card_union_of_disjoint dis,hL,hH] at size
  unfold holes
  omega

private theorem low_holes {freeList ps : List ℕ} {F z d g U : ℕ}
    (part : (freeList ++ ps).Perm (range U)) (apart : Apart d g ps)
    (low : d ≤ F-3*z) (high : F+3*z < U) (space : 10000 ≤ g)
    (big : 10000 ≤ z) : holes freeList (F-3*z) (F+3*z) ≤ z/100 := by
  let A := Finset.Icc (F-3*z) (F+3*z) \ freeList.toFinset
  have miss : ∀ i ∈ A, F-3*z ≤ i ∧ i ≤ F+3*z ∧ i ∈ ps :=
    lost part (fun _ h => h) (fun _ _ up => mem_range.mpr (up.trans_lt high))
  have bound : A.card ≤ (Finset.range (z/100)).card := by
    apply Finset.card_le_card_of_injOn (fun i => (i-(F-3*z))/10000)
    · intro i hi
      obtain ⟨_,le,_⟩ := miss i hi
      apply Finset.mem_range.mpr
      change (i-(F-3*z))/10000 < z/100
      omega
    intro i hi j hj eq
    obtain ⟨a,_,pi⟩ := miss i hi
    obtain ⟨b,_,pj⟩ := miss j hj
    change (i-(F-3*z))/10000 = (j-(F-3*z))/10000 at eq
    by_contra ne
    have := apart i pi j pj (low.trans a) (low.trans b) ne
    omega
  rw [Finset.card_range] at bound
  exact bound

variable {U V p k B D N d l F z g n s : ℕ} {Δ : ℤ} {px py pm : List ℕ} {es : List Edge}

local notation "W" => measured px py es
local notation "w" => height W F

theorem of_profile (pr : Schedule.Profile U V p k B D N d l F z g n Δ s px py pm es)
    (deep : 100*z ≤ F) (big : 10000 ≤ z) :
    Supply (free U V p k px py pm es) F z := by
  have init : (first d l).t ≤ F := by have := pr.space; omega
  have hn := pr.size.large
  have start : 2*d ≤ (first d l).t :=
    ((show 2*d ≤ 2*d+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (show 0 < l by have := pr.long; omega))).trans
      (Nat.le_mul_of_pos_right _ (show 0 < l by have := pr.long; omega))
  have spacing : 10000 ≤ g := by
    have q := Nat.mul_le_mul_right n (show 10000 ≤ 1000000*n by omega)
    have := Nat.le_mul_of_pos_right 10000 (show 0 < n by omega)
    have := pr.scale
    omega
  have accurate := (precision hn
    (show 100*n*n ≤ w by
      linarith only [(pr.width F init le_rfl).2.1,Nat.zero_le N,Nat.zero_le (n*n)])).2.2
  obtain ⟨up,down,hy,hz⟩ := pr.finish
  have test := pr.localTest F init le_rfl
  have part := pr.placed.partition
  have markStart := pr.top.count
  have markEnd := pr.top.room
  have size : U = F+z := pr.top.sizes
  have count : z+s = k := pr.top.width
  have small : tol w n/4 ≤ z/100 := by unfold tol; omega
  refine ⟨simple part,low_holes part.paid pr.spacing.payments (by omega) (by omega)
    spacing big,?_,?_,?_⟩
  · apply local_holes part.paid (fun _ h => h) pr.placed.sums
    · intro i _ hi
      exact mem_range.mpr (by omega)
    exact (test.z.delta (by omega) (by omega)).trans (Nat.add_le_add_left small _)
  · apply local_holes part.yRanks (fun _ h => h) pr.placed.y
    · intro i _ hi
      exact mem_range.mpr (by omega)
    exact (test.y.delta (by omega) (by omega)).trans (Nat.add_le_add_left small _)
  · apply local_holes part.marked pr.top.used pr.placed.x
    · intro i lo hi
      exact mem_interval_iff.mpr (by omega)
    exact (test.x.delta (by omega) (by omega)).trans (Nat.add_le_add_left small _)

theorem reserve_of_profile
    (pr : Schedule.Profile U V p k B D N d l F z g n Δ s px py pm es)
    (deep : 100*z ≤ F) (big : 10000 ≤ z) {xs : List ℕ}
    (nd : xs.Nodup) (early : ∀ x ∈ xs, 100*x ≤ z) (few : 1000*xs.length ≤ z) :
    ∃ f g : ℕ → ℕ, Reserved (free U V p k px py pm es) F z xs f g :=
  (of_profile pr deep big).reserve deep big nd early few

#print axioms of_profile
#print axioms reserve_of_profile

end Cut.Opening.Prepare.Rest
