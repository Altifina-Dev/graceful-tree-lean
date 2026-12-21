import Cut.HeavyCollect
import Cut.BoundaryCharge

/-!
Remove the payments already made at the boundary. The remaining
copies form an indexed family of leaves, keeping a lower bound
for every original site, even when its charge vanishes.
-/

namespace Cut.Heavy
open Piles Boundary Restore.Signed Hall Compress Finset List

variable {V : Type*} {A : Finset V} {t : V → ℕ} {L I : ℕ} {rs : List Payment}
    {a Q : ℤ} {g : V → ℤ} {y : V → Anchor}

private theorem split_paid (inj : Function.Injective g)
    (price : Charges (fun z => ∃ v ∈ A, g v = z) L rs) (low : ∀ v ∈ A, L ≤ t v) :
    ((copies A t).map g).Perm (rs.map Prod.fst ++
      (copies A (fun v => t v - (rs.map Prod.fst).count (g v))).map g) := by
  classical
  apply perm_iff_count.mpr
  intro z
  rw [List.count_append]
  by_cases hit : ∃ v ∈ A, g v = z
  · obtain ⟨v,hv,rfl⟩ := hit
    rw [count_map_of_injective _ _ inj,count_map_of_injective _ _ inj,
      copies_count,copies_count,if_pos hv,if_pos hv]
    have := (price.bound (g v)).trans (low v hv)
    omega
  have none (w : V → ℕ) : z ∉ (copies A w).map g := by
    intro hz
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hv
    obtain ⟨_,rfl⟩ := mem_replicate.mp h
    exact hit ⟨v,mem_toList.mp hx,e⟩
  have missed : z ∉ rs.map Prod.fst := by
    intro hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact hit (price.allowed r hr)
  rw [count_eq_zero_of_not_mem (none _),count_eq_zero_of_not_mem missed,
    count_eq_zero_of_not_mem (none _),Nat.zero_add]

private theorem labels (vs : List V) :
    (univ.toList.map vs.get).Perm vs := by
  have p : univ.toList.Perm (finRange vs.length) := by
    refine (perm_ext_iff_of_nodup (nodup_toList _) (nodup_finRange _)).mpr ?_
    intro z
    simp [mem_finRange]
  simpa only [← ofFn_eq_map,ofFn_get] using p.map vs.get

private theorem left_count [DecidableEq V] (vs : List V) (v : V)
    (b : V → Bool) (x : V → ℤ) :
    vs.count v ≤ Restore.leavesAt (fun i => b (vs.get i)) (fun i => x (vs.get i)) (b v) (x v) := by
  rw [← (labels vs).count_eq,count_eq_countP,countP_map,countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  apply card_le_card
  intro i hi
  obtain ⟨_,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
  have e : vs.get i = v := beq_iff_eq.mp h
  exact mem_filter.mpr ⟨mem_univ _,congrArg b e,congrArg x e⟩

theorem remainder (fit : ∀ z, mag (y z).x ≤ I ∧ (4 : ℤ) ∣ (y z).x)
    (inj : Function.Injective (old y a Q))
    (price : Charges (fun z => ∃ v ∈ A, old y a Q v = z) L rs) (low : ∀ v ∈ A, L ≤ t v) :
    ∃ (m : ℕ) (hi : Fin m → Bool) (off : Fin m → ℤ),
      ((copies A t).map (old y a Q)).Perm (rs.map Prod.fst ++ univ.toList.map
        (fun i => Placement.parent a Q (hi i) (off i))) ∧
      (∀ i, off i ∈ band I) ∧
      ∀ v ∈ A, t v ≤ L + Restore.leavesAt hi off (y v).high ((y v).x / 4) := by
  classical
  let g := old y a Q
  let w (v : V) := t v - (rs.map Prod.fst).count (g v)
  let vs := copies A w
  let b (v : V) := (y v).high
  let x (v : V) := (y v).x / 4
  have eq (v : V) : Placement.parent a Q (b v) (x v) = g v := by
    have := (fit v).2
    unfold g b x old Anchor.label Placement.parent
    omega
  refine ⟨vs.length,fun i => b (vs.get i),fun i => x (vs.get i),?_,?_,?_⟩
  · have p := ((labels vs).map g).symm
    rw [List.map_map] at p
    simp only [eq]
    exact (split_paid inj price low).trans (p.append_left _)
  · intro i
    have := (fit (vs.get i)).1
    unfold mag at this
    change (y (vs.get i)).x / 4 ∈ band I
    rw [band,mem_Icc]
    omega
  intro v hv
  have cmp := left_count vs v b x
  have enough : t v ≤ L + vs.count v := by
    have := price.bound (g v)
    rw [show vs = copies A w from rfl,copies_count,if_pos hv]
    unfold w
    omega
  exact enough.trans (Nat.add_le_add le_rfl cmp)

#print axioms remainder

end Cut.Heavy
