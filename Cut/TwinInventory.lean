import Cut.TwinPairs

/-!
Turn arbitrary lists of requests into one offset per pair at each
small pile. The two large piles keep their individual counts.
-/

namespace Cut.Twin
open List

variable {P D : ℕ} {req : List ℕ}

private def stock (base : ℕ) (req is : List ℕ) :=
  is.flatMap (fun i => replicate (req.count (base+i)/2) i)

private theorem stock_count (base : ℕ) (req : List ℕ) {is : List ℕ}
    (nd : is.Nodup) (x : ℕ) :
    (stock base req is).count x = if x ∈ is then req.count (base+x)/2 else 0 := by
  induction is with
  | nil => simp [stock]
  | cons y ys ih =>
    obtain ⟨fresh,clean⟩ := nodup_cons.mp nd
    have eq := ih clean
    unfold stock at eq ⊢
    rw [flatMap_cons,count_append,eq,count_replicate]
    by_cases h : x = y
    · subst x
      simp [fresh]
    · simp [h,Ne.symm h]

private def offsets (base D : ℕ) (req : List ℕ) := stock base req (range' 1 D)

private theorem offsets_count (base D : ℕ) (req : List ℕ) (x : ℕ) :
    (offsets base D req).count x =
      if 1 ≤ x ∧ x ≤ D then req.count (base+x)/2 else 0 := by
  rw [offsets,stock_count _ _ nodup_range']
  simp only [mem_range'_1]
  split <;> split <;> omega

private theorem offsets_bound (base D : ℕ) (req : List ℕ) :
    ∀ x ∈ offsets base D req, 1 ≤ x ∧ x ≤ D := by
  intro x hx
  have pos := count_pos_iff.mpr hx
  rw [offsets_count] at pos
  split at pos <;> omega

private theorem small_count (P D : ℕ) (req : List ℕ) (x : ℕ) :
    (requests P false (offsets 0 D req)).count x =
      if 1 ≤ x ∧ x ≤ D then 2*(req.count x/2) else 0 := by
  have eq : parent P false = id := by funext i; rfl
  rw [requests,eq,map_id,count_append,offsets_count,Nat.zero_add]
  split <;> omega

private theorem large_count (P D : ℕ) (req : List ℕ) (x : ℕ) :
    (requests P true (offsets P D req)).count x =
      if P < x ∧ x ≤ P+D then 2*(req.count x/2) else 0 := by
  have eq : parent P true = (P+·) := by funext i; rfl
  rw [requests,eq,count_append]
  by_cases le : P ≤ x
  · have c := count_map_of_injective (offsets P D req) (P+·)
      (fun _ _ h => Nat.add_left_cancel h) (x-P)
    rw [Nat.add_sub_of_le le,offsets_count,Nat.add_sub_of_le le] at c
    rw [c]
    split <;> split <;> omega
  · have miss : x ∉ (offsets P D req).map (P+·) := by
      intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      omega
    rw [count_eq_zero_of_not_mem miss]
    split <;> omega

theorem unpack (wide : D < P)
    (bounds : ∀ p ∈ req, p ≤ D ∨ (P ≤ p ∧ p ≤ P+D))
    (pairs : ∀ p, p ≠ 0 → p ≠ P → Even (req.count p)) :
    ∃ ys xs : List ℕ, (∀ i ∈ ys, 1 ≤ i ∧ i ≤ D) ∧ (∀ i ∈ xs, 1 ≤ i ∧ i ≤ D) ∧
      (requests P true ys ++ requests P false xs ++
       replicate (req.count 0) 0 ++ replicate (req.count P) P).Perm req := by
  refine ⟨_,_,offsets_bound P D req,offsets_bound 0 D req,perm_iff_count.mpr ?_⟩
  intro x
  simp only [count_append,large_count,small_count,count_replicate,beq_iff_eq]
  by_cases hx : x = 0
  · subst x
    split_ifs <;> omega
  by_cases hp : x = P
  · subst x
    split_ifs <;> omega
  obtain ⟨n,ev⟩ := pairs x hx hp
  have h : req.count x = 0 ∨ x ≤ D ∨ P ≤ x ∧ x ≤ P+D := by
    by_cases hit : x ∈ req
    · exact .inr (bounds x hit)
    · exact .inl (count_eq_zero_of_not_mem hit)
  split_ifs <;> omega

#print axioms unpack

end Cut.Twin
