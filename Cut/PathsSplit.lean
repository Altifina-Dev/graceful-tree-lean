import Cut.PathsRanges

/-!
Select the two halves of the free sums and the three roles of the new
X positions. These choices precede pairings of old paths and matching.
-/

namespace Cut.Opening
open List Exchange

private theorem select_min {u e : ℕ} {xs : List ℕ}
    (h : Block u e xs) (hd : xs.Nodup) (hz : 0 < xs.length) :
    ∃ x ys, xs.Perm (x :: ys) ∧ u ≤ x+e ∧ x ≤ u+e ∧ Block (u+1) e ys := by
  have ne : xs.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil xs (by rintro rfl; simp at hz)
    exact ⟨x,mem_toFinset.mpr hx⟩
  let x := xs.toFinset.min' ne
  have hx : x ∈ xs := mem_toFinset.mp (Finset.min'_mem _ _)
  have least (i : ℕ) (hi : i ∈ xs) : x ≤ i :=
    Finset.min'_le _ _ (mem_toFinset.mpr hi)
  have sub : xs.toFinset ⊆ Finset.Icc x (u+xs.length+e-1) := by
    intro i hi
    have hi' := mem_toFinset.mp hi
    have := h _ hi'
    exact Finset.mem_Icc.mpr ⟨least i hi',by omega⟩
  have k := Finset.card_le_card sub
  rw [Nat.card_Icc,toFinset_card_of_nodup hd] at k
  have perm := perm_cons_erase hx
  have len := perm.length_eq
  rw [length_cons] at len
  have no := (nodup_cons.mp (perm.nodup hd)).1
  have hx' := h _ hx
  refine ⟨x,xs.erase x,perm,hx'.1,by omega,?_⟩
  intro i hi
  have hi' := mem_of_mem_erase hi
  have ne : i ≠ x := fun eq => no (eq ▸ hi)
  have := least i hi'
  have := h _ hi'
  omega

theorem Block.cut {u e : ℕ} {xs : List ℕ} (h : Block u e xs) (hd : xs.Nodup)
    {k : ℕ} (hk : k ≤ xs.length) :
    ∃ ys zs, xs.Perm (ys ++ zs) ∧ ys.length = k ∧ Block u e ys ∧ Block (u+k) e zs := by
  induction k generalizing u xs with
  | zero => exact ⟨[],xs,Perm.refl _,rfl,by simp [Block],h⟩
  | succ k ih =>
    obtain ⟨x,tail,hp,hx,hx',ht⟩ := select_min h hd (by omega)
    have len := hp.length_eq
    rw [length_cons] at len
    obtain ⟨ys,zs,hq,hl,hy,hz⟩ := ih ht (nodup_cons.mp (hp.nodup hd)).2 (by omega)
    refine ⟨x :: ys,zs,hp.trans (hq.cons _),by rw [length_cons,hl],?_,?_⟩
    · intro i hi
      rw [length_cons]
      rcases mem_cons.mp hi with rfl | hi
      · omega
      · have := hy _ hi
        omega
    · rw [show u+k.succ = u+1+k by omega]
      exact hz

theorem Block.translate {u k e δ : ℕ} {xs : List ℕ} (h : Block (u+k) e xs)
    (ht : e+k ≤ δ) : Block u δ xs := by
  intro i hi
  have := h _ hi
  omega

theorem Block.remove {u e δ : ℕ} {xs ys zs : List ℕ} (h : Block u e xs)
    (hp : xs.Perm (ys ++ zs)) (ht : e+ys.length ≤ δ) : Block u δ zs := by
  intro i hi
  have := h.perm hp i (mem_append_right _ hi)
  rw [length_append] at this
  omega

/-- Select the new path starts from a specified short initial part of
the new marks. Every nonmark has to be in the same part of X. -/
theorem roles {xs marks : List ℕ} {top births : ℕ}
    (hx : xs.Nodup) (hm : marks.Nodup) (hs : marks ⊆ xs)
    (hp : births ≤ (marks.filter (· < top)).length)
    (cover : ∀ i ∈ xs, top ≤ i → i ∈ marks) :
    ∃ a b c, xs.Perm (a ++ (b ++ c)) ∧ marks.Perm (a ++ c) ∧ a.length = births ∧
      ∀ i ∈ a ++ b, i < top := by
  let a := (marks.filter (· < top)).take births
  have ha : a ⊆ marks := fun _ hi => (mem_filter.mp (mem_of_mem_take hi)).1
  have hd : a.Nodup := (hm.filter _).take
  obtain ⟨mid,hm',hm''⟩ := subperm_of_subset hd ha
  obtain ⟨c,hc⟩ := hm''.exists_perm_append
  have mac := hc.trans (hm'.append_right _)
  obtain ⟨middle,hx',hx''⟩ := subperm_of_subset hm hs
  obtain ⟨b,hb⟩ := hx''.exists_perm_append
  have mx := hb.trans (hx'.append_right _)
  have out := mx.trans (mac.append_right b)
  rw [append_assoc] at out
  refine ⟨a,b,c,out.trans (perm_append_comm.append_left _),mac,
    by simp [a, Nat.min_eq_left hp],?_⟩
  intro i hi
  rcases mem_append.mp hi with ha | hb
  · have := (mem_filter.mp (mem_of_mem_take ha)).2
    exact of_decide_eq_true this
  · by_contra hn
    have h' := cover i (mx.symm.subset (mem_append_right _ hb)) (by omega)
    have hdup : (marks ++ b).Nodup := by
      exact mx.nodup hx
    exact (nodup_append.mp hdup).2.2 i h' i hb rfl

#print axioms Block.cut
#print axioms roles

end Cut.Opening
