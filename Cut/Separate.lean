import Cut.Cells
import Mathlib.Data.List.Nodup

/-! No two different cells of a column are identical as affine forms. -/
namespace Cut.Rotation.Fresh

open List

def source (g : Tag) : Edge := g.2.1.getD g.1

noncomputable def shape (d : Edge) : Option Edge → Pair
  | none => (-1,1)
  | some e => weights e d

theorem code (s : ℕ) (g : Tag) (a : Var) :
    coeff s g a = gradient s g.2.2 (shape g.1 g.2.1) (source g) a := by
  rcases g with ⟨d,_|e,i⟩ <;> rfl

variable {es : List Edge} {s : ℕ} {d : Edge} {i j : ℕ} {o u : Option Edge}

theorem source_mem {g : Tag} (hg : Live s es g) : source g ∈ es := by
  unfold source
  cases h : g.2.1 with
  | none => exact hg.1
  | some e => exact hg.2.1 e h

theorem moving (ho : Oriented es) (hg : Live s es (d,o,i)) (h : o ≠ some d) :
    shape d o ≠ (0,0) := by
  cases o with
  | none => change ((-1,1) : Pair) ≠ (0,0); decide
  | some e =>
    exact weight_ne ho (hg.2.1 e rfl) hg.1 (fun he => h (congrArg some he.symm))

theorem active (hs : 3 ≤ s) (ho : Oriented es) (hg : Live s es (d,o,i))
    (h : o ≠ some d) : ∃ v, Valid s v ∧ coeff s (d,o,i) v ≠ 0 := by
  simp_rw [code]
  exact gradient_nonzero hs hg.2.2 (moving ho hg h) (no_self ho (source_mem hg))

theorem different_sources (hs : 3 ≤ s) (ho : Oriented es)
    (hg : Live s es (d,o,i)) (hh : Live s es (d,u,j))
    (he : ∀ v, Valid s v → coeff s (d,o,i) v = coeff s (d,u,j) v)
    (h : o ≠ some d) : o = u ∧ i = j := by
  have hn := no_self ho (source_mem hg)
  have hw := moving ho hg h
  have hn' : u ≠ some d := by
    rintro rfl
    obtain ⟨v,hv,hne⟩ := active hs ho hg h
    exact hne ((he v hv).trans (zero_request _ _ _ _ (no_self ho hg.1)))
  simp_rw [code] at he
  have ns : source (d,u,j) ≠ (source (d,o,i)).swap := by
    intro ht
    have hu := source_mem hh
    rw [ht] at hu
    exact ho _ _ (source_mem hg) hu
  have hf := same_edge hs hg.2.2 hw hn ns he
  have heq : o = u := by
    cases o <;> cases u <;> simp [source] at hf h hn' ⊢ <;> grind
  subst u
  exact ⟨rfl,same_index hs hg.2.2 hh.2.2 hw hn he⟩

theorem different_cells {g g' : Tag} {X : Orders} (S : Pot)
    (hs : 3 ≤ s) (ho : Oriented es) (hg : Live s es g) (hh : Live s es g')
    (hd : g.1 = g'.1) (hne : g ≠ g')
    (nd : ∀ e ∈ es, (X e).length = s ∧ (X e).Nodup) :
    entry s S X g 0 ≠ entry s S X g' 0 ∨ ∃ v, Valid s v ∧ coeff s g v ≠ coeff s g' v := by
  rcases g with ⟨d,o,i⟩
  rcases g' with ⟨d',u,j⟩
  change d = d' at hd
  subst d'
  by_contra! h
  obtain ⟨hv,he⟩ := h
  by_cases hw : o = some d
  · subst o
    have hu : u = some d := by
      by_contra hn
      obtain ⟨v,hv',hm⟩ := active hs ho hh hn
      exact hm ((he v hv').symm.trans (zero_request _ _ _ _ (no_self ho hg.1)))
    subst u
    obtain ⟨hl,hd⟩ := nd d hg.1
    have hi : i < (X d).length := hl.symm ▸ hg.2.2
    have hj : j < (X d).length := hl.symm ▸ hh.2.2
    rw [request _ _ _ _ _ _ (no_self ho hg.1),request _ _ _ _ _ _ (no_self ho hg.1),
      atIndex,atIndex,getElem?_eq_getElem hi,getElem?_eq_getElem hj] at hv
    have hij : i = j := hd.getElem_inj_iff.mp hv
    exact hne (by rw [hij])
  · obtain ⟨rfl,rfl⟩ := different_sources hs ho hg hh he hw
    exact hne rfl

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.different_cells
