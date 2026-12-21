import Cut.Fresh

/-! A moving difference involves one column and at most two consecutive
indices. Its scalar coefficients distinguish the source and the index. -/
namespace Cut.Rotation.Fresh

open Point

abbrev Var := ℕ × Point
abbrev Pair := ℤ × ℤ

def next (s i : ℕ) := if i+1 = s then 0 else i+1

def wave (s i : ℕ) (u : Pair) (j : ℕ) :=
  (if j = i then u.1 else 0) + (if j = next s i then u.2 else 0)

def pole (e : Edge) (a : Point) :=
  (if a = e.1 then (1:ℤ) else 0) - (if a = e.2 then 1 else 0)

def gradient (s i : ℕ) (u : Pair) (e : Edge) (v : Var) :=
  wave s i u v.1 * pole e v.2

def Valid (s : ℕ) (v : Var) := v.1 < s

variable {s i j : ℕ} {u w : Pair} {e d : Edge}

theorem pulse (hs : 3 ≤ s) (hi : i < s) (hu : u ≠ (0,0)) :
    ∃ k < s, wave s i u k ≠ 0 := by
  have hn : i ≠ next s i := by unfold next; split <;> omega
  by_cases h : u.1 = 0
  · have hh : u.2 ≠ 0 := fun hw => hu (Prod.ext h hw)
    exact ⟨next s i,by unfold next; split <;> omega,by simp [wave,Ne.symm hn,hh]⟩
  · exact ⟨i,hi,by simp [wave,hn,h]⟩

theorem wave_inj (hs : 3 ≤ s) (hi : i < s) (hj : j < s) (hu : u ≠ (0,0))
    (h : ∀ k < s, wave s i u k = wave s j u k) : i = j := by
  by_contra hn
  have hi' : next s i < s := by unfold next; split <;> omega
  have he := h i hi
  have hf := h (next s i) hi'
  have hg := h j hj
  have ha : i ≠ next s i := by unfold next; split <;> omega
  have hb : j ≠ next s j := by unfold next; split <;> omega
  have hc : next s i ≠ next s j := by unfold next; split_ifs <;> omega
  have h₁ : u.1 = 0 := by
    by_cases hw : i = next s j
    · have h' : j ≠ next s i := by unfold next at hw ⊢; split_ifs at hw ⊢ <;> omega
      simpa [wave,Ne.symm hn,hb,h',eq_comm (a := (0:ℤ))] using hg
    · simpa [wave,ha,hn,hw] using he
  have h₂ : u.2 = 0 := by simpa [wave,h₁,hc] using hf
  exact hu (Prod.ext h₁ h₂)

theorem gradient_nonzero (hs : 3 ≤ s) (hi : i < s) (hu : u ≠ (0,0))
    (he : e.1 ≠ e.2) : ∃ v, Valid s v ∧ gradient s i u e v ≠ 0 := by
  obtain ⟨k,hk,h⟩ := pulse hs hi hu
  exact ⟨(k,e.1),hk,by simp [gradient,pole,he,h]⟩

theorem same_edge (hs : 3 ≤ s) (hi : i < s) (hu : u ≠ (0,0))
    (he : e.1 ≠ e.2) (hd : d ≠ e.swap)
    (h : ∀ v, Valid s v → gradient s i u e v = gradient s j w d v) :
    d = e := by
  obtain ⟨k,hk,hk'⟩ := pulse hs hi hu
  have h₁ := h (k,e.1) hk
  have h₂ := h (k,e.2) hk
  have a : e.1 = d.1 ∨ e.1 = d.2 := by
    by_contra! h'
    simp [gradient,pole,he,h'.1,h'.2,hk'] at h₁
  have b : e.2 = d.1 ∨ e.2 = d.2 := by
    by_contra! h'
    simp [gradient,pole,Ne.symm he,h'.1,h'.2,hk'] at h₂
  rcases a with h₁ | h₁ <;> rcases b with h₂ | h₂
  · exact (he (h₁.trans h₂.symm)).elim
  · exact Prod.ext h₁.symm h₂.symm
  · exact (hd (Prod.ext h₂.symm h₁.symm)).elim
  · exact (he (h₁.trans h₂.symm)).elim

theorem same_index (hs : 3 ≤ s) (hi : i < s) (hj : j < s) (hu : u ≠ (0,0))
    (he : e.1 ≠ e.2)
    (h : ∀ v, Valid s v → gradient s i u e v = gradient s j u e v) :
    i = j := by
  apply wave_inj hs hi hj hu
  intro k hk
  simpa [gradient,pole,he] using h (k,e.1) hk

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.same_edge
#print axioms Cut.Rotation.Fresh.same_index
