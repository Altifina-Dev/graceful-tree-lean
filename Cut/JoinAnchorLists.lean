import Cut.JoinEarlyAssign

/-!
The positions and sums from each round of run placement form the
exclusion list for the following round. We use both lists for the
numerical bound, even though each kind excludes only its own kind.
-/

namespace Cut.Join.Grid

open Finset G57

namespace Run

variable {ι : Type*} {A : Finset ι} {f : ι → Run} {g Q : ℕ}
    {used : Bool → List ℕ} {r : Ranks ι}

def extended (w : Run) : Run := {w with n := w.n + w.joined.toNat}
def bills (A : Finset ι) (f : ι → Run) := jobs A (fun i => (f i).extended)

noncomputable def added (A : Finset ι) (f : ι → Run) (r : Ranks ι) (b : Bool) :=
  if b then (bills A f).toList.map (sumRank r) else (jobs A f).toList.map r

noncomputable def updated (A : Finset ι) (f : ι → Run) (used : Bool → List ℕ)
    (r : Ranks ι) (b : Bool) := used b ++ added A f r b

theorem mem_bills {x : ι × ℕ} : x ∈ bills A f ↔ edges A f x := mem_jobs

theorem mem_updated {x : ι × ℕ} (hx : x ∈ jobs A f) :
    r x ∈ updated A f used r false :=
  List.mem_append_right _ (List.mem_map_of_mem (mem_toList.mpr hx))

theorem mem_sum {x : ι × ℕ} (hx : edges A f x) :
    sumRank r x ∈ updated A f used r true :=
  List.mem_append_right _ (List.mem_map_of_mem (mem_toList.mpr (mem_bills.mpr hx)))

theorem count (h : ∀ i ∈ A, (f i).n ≤ Q) : (jobs A f).card ≤ Q*A.card := by
  have sub : jobs A f ⊆ A ×ˢ Icc 1 Q := by
    intro x hx
    obtain ⟨hi,hl,hu⟩ := mem_jobs.mp hx
    exact mem_product.mpr ⟨hi,mem_Icc.mpr ⟨hl,hu.trans (h _ hi)⟩⟩
  have := card_le_card sub
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm] at this
  exact this

theorem updated_length (h : ∀ i ∈ A, (f i).n ≤ Q) (used : Bool → List ℕ)
    (r : Ranks ι) (b : Bool) :
    (updated A f used r b).length ≤ (used b).length + (Q+1)*A.card := by
  rw [updated,List.length_append]
  apply Nat.add_le_add_left
  unfold added
  split <;> rw [List.length_map,length_toList]
  · apply count
    intro i hi
    have := h i hi
    have := Bool.toNat_le (f i).joined
    simp only [extended]
    omega
  · exact (count h).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem Positioned.spacing (h : Positioned A f used g r) (b : Bool)
    (hu : (used b).Pairwise (separated g)) :
    (updated A f used r b).Pairwise (separated g) := by
  apply List.pairwise_append.mpr
  refine ⟨hu,?_,?_⟩
  · cases b
    · apply List.pairwise_map.mpr
      exact (nodup_toList _).pairwise_of_forall_ne (fun _ hx _ hy =>
        h.distinct _ (mem_toList.mp hx) _ (mem_toList.mp hy))
    · apply List.pairwise_map.mpr
      exact (nodup_toList _).pairwise_of_forall_ne (fun _ hx _ hy =>
        h.sums _ (mem_bills.mp (mem_toList.mp hx)) _ (mem_bills.mp (mem_toList.mp hy)))
  · intro x hx y hy
    cases b
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact (h.clear _ (mem_toList.mp hz) x hx).symm
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact (h.fresh _ (mem_bills.mp (mem_toList.mp hz)) x hx).symm

end Run

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

theorem leg_count (A : Finset (Leg m)) : A.card ≤ 2*m := by
  have := card_le_univ A
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm] at this
  exact this

namespace Parameters

variable (a : Parameters p K J B E h g W Q)
include a

theorem band_room {o s n k : ℕ} (h₁ : o ≤ 10*(Q+2)*m)
    (h₂ : s ≤ 10*(Q+2)*m) (hn : n ≤ 10*m) (hk : k ≤ K) :
    2*g*(3*(o+s+3*((k+3)*(2*n)))) < E*m := by
  have hm := a.size
  have count : (k+3)*(2*n) ≤ (K+3)*(20*m) :=
    Nat.mul_le_mul (by omega) (by omega)
  have cut : o+s+3*((k+3)*(2*n)) ≤ 100*(Q+K+10)*m := by
    linarith only [h₁,h₂,count,Nat.zero_le (Q*m),Nat.zero_le (K*m),hm]
  calc
    _ ≤ 2*g*(3*(100*(Q+K+10)*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cut)
    _ = 600*(g*((Q+K+10)*m)) := by ring
    _ < 10000*(g*((Q+K+10)*m)) := Nat.mul_lt_mul_of_pos_right (by decide)
      (Nat.mul_pos a.gap (Nat.mul_pos (by omega) (by omega)))
    _ = 10000*g*(Q+K+10)*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ a.space

theorem band_gap : g ≤ E*m :=
  a.wide.trans (Nat.le_mul_of_pos_right _ (by have := a.size; omega))

end Parameters

#print axioms Run.Positioned.spacing
#print axioms Parameters.band_room

end Cut.Join.Grid
