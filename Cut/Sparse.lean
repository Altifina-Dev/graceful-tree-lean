import Cut.Cells

/-! A scalar perturbation touches at most 24 cells. -/
namespace Cut.Rotation.Fresh

open Point Finset

def incident (es : List Edge) (a : Point) :=
  es.toFinset.filter (fun e => a = e.1 ∨ a = e.2)

def Degree (es : List Edge) := ∀ a, (incident es a).card ≤ 3

theorem degree_three : Degree three := by intro a; cases a <;> decide
theorem degree_six : Degree six := by intro a; cases a <;> decide

def prev (s j : ℕ) := if j = 0 then s-1 else j-1

noncomputable def fan (s : ℕ) (es : List Edge) (j : ℕ) (e : Edge) : Finset Tag :=
  {(e,none,j),(e,none,prev s j)} ∪
  ((incident es ((role e).symm r)).image fun d => (d,some e,j)) ∪
  ((incident es ((role e).symm t)).image fun d => (d,some e,prev s j))

theorem fan_bound {es : List Edge} (h : Degree es) (s j : ℕ) (e : Edge) :
    (fan s es j e).card ≤ 8 := by
  unfold fan
  have ha : ({(e,none,j),(e,none,prev s j)} : Finset Tag).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ha (card_image_le.trans (h _))))
    (card_image_le.trans (h _)))

theorem prev_next {i s : ℕ} (_hi : i < s) : prev s (next s i) = i := by
  unfold next
  split
  · simp [prev]; omega
  · simp [prev]

theorem touches {s i : ℕ} {u : Pair} {a : Var} {e : Edge}
    (hi : i < s) (h : gradient s i u e a ≠ 0) :
    (a.2 = e.1 ∨ a.2 = e.2) ∧
    ((i = a.1 ∧ u.1 ≠ 0) ∨ (i = prev s a.1 ∧ u.2 ≠ 0)) := by
  constructor
  · by_contra! h'
    simp [gradient,pole,h'.1,h'.2] at h
  · have hh : wave s i u a.1 ≠ 0 := by
      intro hw; exact h (by rw [gradient,hw,zero_mul])
    unfold wave at hh
    by_cases hw : a.1 = next s i
    · rw [if_pos hw] at hh
      rw [hw,prev_next hi]
      by_cases he : u.2 = 0
      · rw [he,add_zero,hw] at hh
        split at hh <;> simp_all
      · exact Or.inr ⟨rfl,he⟩
    · rw [if_neg hw,add_zero] at hh
      split at hh
      next h' => exact Or.inl ⟨h'.symm,hh⟩
      next => contradiction

theorem affected {s : ℕ} {es : List Edge} {a : Var} {g : Tag}
    (hg : Live s es g) (ht : coeff s g a ≠ 0) :
    g ∈ (incident es a.2).biUnion (fan s es a.1) := by
  rcases g with ⟨d,_ | e,i⟩
  · obtain ⟨h₁,h₂⟩ := touches (e := d) (u := (-1,1)) (a := a) hg.2.2 ht
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨List.mem_toFinset.mpr hg.1,h₁⟩,?_⟩
    unfold fan
    refine mem_union_left _ (mem_union_left _ ?_)
    dsimp only at h₂
    rcases h₂ with ⟨he,_⟩ | ⟨he,_⟩ <;> simp [he]
  · obtain ⟨h₁,h₂⟩ := touches (e := e) (u := weights e d) (a := a) hg.2.2 ht
    refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr (hg.2.1 e rfl),h₁⟩,?_⟩
    unfold fan
    dsimp only at h₂
    rcases h₂ with ⟨hi,hw⟩ | ⟨hi,hw⟩
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨d,mem_filter.mpr ⟨List.mem_toFinset.mpr hg.1,?_⟩,by simp [hi]⟩))
      by_contra! neg
      simp only [Ne,Equiv.symm_apply_eq] at neg
      obtain ⟨hl,hr⟩ := neg
      simp only [weights] at hw
      generalize role e d.1 = b,role e d.2 = c at *
      cases b <;> cases c <;> contradiction
    · refine mem_union_right _ (mem_image.mpr
        ⟨d,mem_filter.mpr ⟨List.mem_toFinset.mpr hg.1,?_⟩,by simp [hi]⟩)
      by_contra! neg
      simp only [Ne,Equiv.symm_apply_eq] at neg
      obtain ⟨hl,hr⟩ := neg
      simp only [weights] at hw
      generalize role e d.1 = b,role e d.2 = c at *
      cases b <;> cases c <;> contradiction

theorem sparse {s : ℕ} {es : List Edge} (hd : Degree es) (a : Var)
    (E : Finset Tag) (hE : ∀ g ∈ E, Live s es g) :
    (E.filter fun g => coeff s g a ≠ 0).card ≤ 24 := by
  have sub : (E.filter fun g => coeff s g a ≠ 0) ⊆
      (incident es a.2).biUnion (fan s es a.1) := by
    intro g hg
    exact affected (hE _ (mem_filter.mp hg).1) (mem_filter.mp hg).2
  exact (card_le_card sub).trans
    ((card_biUnion_le_card_mul _ _ 8 (fun e _ => fan_bound hd s a.1 e)).trans
      (Nat.mul_le_mul_right _ (hd _)))

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.sparse
