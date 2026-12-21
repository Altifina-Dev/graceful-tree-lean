import Cut.ManyGap
import Cut.ManyAvail

/-! Initial holes, contraction and exact central completion. The
ordinary rows M never take part in repair, so all of them survive. -/

namespace Cut.Many
open Tiles List
noncomputable section

def Full (m : ℕ) (Q : List Row) :=
  (∀ a ∈ Q, a.Balanced) ∧ ∀ c, (band m).toList.Perm (Q.map (col c))

variable {r h m b D : ℕ} {L M : List Row}

theorem whole (m : ℕ) : Targets m 0 (fun _ => (band m).toList) := by
  have z : (band m).toList.sum = 0 := symmetric_sum (by
    intro x hx
    rwa [mem_band,abs_neg,← mem_band])
  exact ⟨fun _ => ⟨Finset.nodup_toList _,fun _ hx => Finset.mem_Icc.mp (Finset.mem_toList.mp hx)⟩,
    fun _ => rfl,by simp,by simp [z]⟩

theorem rest (g : Partial m L) :
    ∃ T : Columns, ∀ c, (band m).toList.Perm (T c ++ L.map (col c)) := by
  have one (c) : ∃ U, (band m).toList.Perm (U ++ L.map (col c)) := by
    have sub : L.map (col c) ⊆ (band m).toList :=
      fun _ hx => Finset.mem_toList.mpr (low_coord g hx)
    obtain ⟨s,hp,hs⟩ := subperm_of_subset (g.1 c) sub
    obtain ⟨t,ht⟩ := hs.exists_perm_append
    exact ⟨t,(ht.trans (hp.append_right _)).trans perm_append_comm⟩
  choose T h using one
  exact ⟨T,h⟩

theorem center {U : Columns} {J : List Row} (solve : Exchange.MatchCentered r (r/D))
    (valid : ∀ a ∈ J, a.Balanced)
    (cover : ∀ c, (band m).toList.Perm (U c ++ J.map (col c)))
    (small : ∀ c, ∀ x ∈ U c, x ∈ band r)
    (space : size r + J.length ≤ size m + r/D) :
    ∃ Q, Full m Q ∧ J ⊆ Q := by
  obtain ⟨bounds,len,total⟩ := (whole m).residual valid cover
  have ok (c) : Exchange.Centered r (U c) :=
    ⟨(bounds c).1,fun _ hx => Finset.mem_Icc.mp (small _ _ hx)⟩
  have enough : size r ≤ (U 0).length + r/D := by
    have eq := (cover 0).length_eq
    rw [length_append,length_map,Finset.length_toList,band_card] at eq
    unfold size at *
    omega
  obtain ⟨w,wx,wz⟩ := solve _ _ _ (ok 0) (ok 1) (ok 2)
    (len _).symm (len _).symm enough total
  let Z := (U 0).map fun x => Row.mk x (w x) (-(x+w x))
  have cols (i) : (U i).Perm (Z.map (col i)) := by
    unfold Z
    rw [map_map]
    rcases col_cases i with rfl | rfl | rfl
    · exact Perm.of_eq (map_id _).symm
    · exact wx.symm
    exact wz.symm
  refine ⟨Z++J,⟨?_,fun c => ?_⟩,subset_append_right ..⟩
  · intro a ha
    rcases mem_append.mp ha with v | v
    · obtain ⟨x,_,rfl⟩ := mem_map.mp v
      unfold Row.Balanced
      dsimp
      omega
    exact valid _ v
  rw [map_append]
  exact (cover c).trans ((cols c).append_right _)

theorem completed {d : ℕ} (legal : Partial m (L++M))
    (supply : Rich r h b L) (extent : m ≤ radius r (b+1))
    (outside : ∀ (i : Fin 3) (T : List ℤ), T.Nodup → (∀ x ∈ T, x ∈ band m) →
      (∀ x ∈ T, x ∉ (L++M).map (col i)) →
      (T.filter fun x => decide (h < level r x)).length ≤ d)
    (room : 12*(8^(b+1)*d) ≤ r)
    (solve : Exchange.MatchCentered (radius r h) (radius r h / D))
    (space : size (radius r h) + (L++M).length ≤ size m + radius r h/D) :
    ∃ Q, Full m Q ∧ M ⊆ Q := by
  obtain ⟨T,split⟩ := rest legal
  have separate (i) := nodup_append.mp ((split i).nodup (Finset.nodup_toList _))
  have bd (i) (x) (hx : x ∈ T i) : x ∈ band m :=
    Finset.mem_toList.mp ((split i).symm.subset (mem_append_left _ hx))
  have cap (i) (x) (hx : x ∈ T i) : level r x ≤ b+1 := by
    rw [level_le,mem_band]
    exact (mem_band.mp (bd i x hx)).trans (by exact_mod_cast extent)
  have pay (i) : bill r h (T i) ≤ 8^(b+1)*d := by
    refine (bill_bound (cap i)).trans (Nat.mul_le_mul_left _
      (outside i _ (separate i).1 (bd i) ?_))
    exact fun x hx hy => (separate i).2.2 x hx x hy rfl
  have cost : 2*([ ] : List Row).length + 4*cost r h T ≤ r := by
    have := pay 0
    have := pay 1
    have := pay 2
    unfold Many.cost
    rw [length_nil]
    omega
  obtain ⟨U,J,bal,len,covered,small⟩ := repair supply
    (fun a ha => (legal.2 a (mem_append_left _ ha)).1) T [] L (Perm.refl _) cost cap
  have cover (i) : (band m).toList.Perm (U i ++ (J++M).map (col i)) := by
    have orig := split i
    rw [map_append,← append_assoc] at orig
    rw [map_append,← append_assoc]
    exact orig.trans ((covered i).append_right _)
  have good (a) (ha : a ∈ J++M) : a.Balanced :=
    (mem_append.mp ha).elim (bal a) (fun h => (legal.2 a (mem_append_right _ h)).1)
  obtain ⟨Q,full,keep⟩ := center solve good cover small
    (by rw [length_append] at space ⊢; omega)
  exact ⟨Q,full,fun _ hx => keep (mem_append_right _ hx)⟩

#print axioms completed
end
end Cut.Many
