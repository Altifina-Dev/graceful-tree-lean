import Cut.Sparse
import Cut.Support

/-! The quantitative local hypothesis for rotation. A test consists of a
column, a constant and a sign. Repeated tests can be erased. -/
namespace Cut.Rotation.Fresh

open Finset

abbrev Test := Edge × ℤ × ℤ
abbrev Admissible := Edge → ℤ → Prop

def Rich (s : ℕ) (K : ℤ) (es : List Edge) (ok : Admissible) :=
  ∀ C : Finset Test, C.card ≤ 24 →
    (∀ b ∈ C, b.1 ∈ es ∧ (b.2.2 = 1 ∨ b.2.2 = -1) ∧
      ∀ t, Within (K/10) t → Within (6*K) (b.2.1 + b.2.2*t)) →
    ∃ T : Finset ℤ, 1008 * s < T.card ∧
      ∀ t ∈ T, Within (K/10) t ∧ ∀ b ∈ C, ok b.1 (b.2.1 + b.2.2*t)

variable {s : ℕ} {S : Pot} {K : ℤ} {es : List Edge} {X : Orders}

theorem cell_bound (hs : 3 ≤ s) (hk : 10 ≤ K) (h : Ordered es s K S X)
    {g : Tag} (hg : Live s es g) (v : Values) (hv : ∀ i, Within (K/10) (v i)) :
    Within (6*K) (entry s S X g v) := by
  apply small (s := s) (by omega) hk (z := perturb s v) (fun i a => hv _) h g.1 hg.1
  rw [← read_cells]
  exact List.mem_map.mpr ⟨g,mem_cells.mpr ⟨rfl,hg.2⟩,rfl⟩

theorem choose_frame (hs : 3 ≤ s) (hk : 10 ≤ K) (h : Ordered es s K S X)
    (ho : Oriented es) (hc : es.length ≤ 6) (hd : Degree es)
    (nd : ∀ e ∈ es, (X e).Nodup)
    {ok : Admissible} (rich : Rich s K es ok) (ha : ∀ e ∈ es, ∀ x ∈ X e, ok e x) :
    ∃ v : Values, (∀ a, Within (K/10) (v a)) ∧
      (∀ g ∈ grid s es, ok g.1 (entry s S X g v)) ∧
      ∀ g ∈ grid s es, ∀ g' ∈ grid s es, g.1 = g'.1 → g ≠ g' →
        entry s S X g v ≠ entry s S X g' v := by
  refine choose (vars s) (grid s es) (entry s S X) (coeff s) (fun g => ok g.1)
    (fun g g' => g.1 = g'.1) (K/10) ?_ ?_ ?_ ?_ (by omega)
  · intro a _ g hg
    exact change _ _ _ (mem_grid.mp hg).2.2 a
  · intro a _ v hz hv
    let A := (grid s es).filter fun g => coeff s g a ≠ 0
    let f := fun g : Tag => (g.1,entry s S X g v,coeff s g a)
    have hA : A.card ≤ 24 := sparse hd a _ (fun g hg => mem_grid.mp hg)
    have hb (b : Test) (hb : b ∈ A.image f) :
        b.1 ∈ es ∧ (b.2.2 = 1 ∨ b.2.2 = -1) ∧
        ∀ t, Within (K/10) t → Within (6*K) (b.2.1 + b.2.2*t) := by
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
      obtain ⟨hl,hm⟩ := mem_filter.mp hg
      have hw := mem_grid.mp hl
      refine ⟨hw.1,unit_coeff hs hw a hm,?_⟩
      intro t ht
      change Within (6*K) (entry s S X g v + coeff s g a*t)
      rw [← change S X g hw.2.2 a v t hz]
      apply cell_bound hs hk h hw
      intro j
      by_cases hj : j = a
      · subst j; simpa using ht
      · rw [Function.update_of_ne hj]; exact hv j
    obtain ⟨T,ht,tests⟩ := rich (A.image f) (card_image_le.trans hA) hb
    refine ⟨T,lt_of_le_of_lt ?_ ht,?_⟩
    · have hsize := Nat.mul_le_mul hA (grid_size hc s)
      rwa [← Nat.mul_assoc] at hsize
    · intro t hT
      exact ⟨(tests _ hT).1,fun g hg hn => (tests _ hT).2 _
        (mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,hn⟩,rfl⟩)⟩
  · rintro ⟨d,o,i⟩ hg
    have hg' := mem_grid.mp hg
    by_cases hw : o = some d
    · subst o
      left
      have h' := hg'.2.2
      have hl := (h d hg'.1).1
      have hi : i < (X d).length := by rw [hl]; exact h'
      rw [request _ _ _ _ _ _ (no_self ho hg'.1),atIndex,List.getElem?_eq_getElem hi]
      exact ha d hg'.1 _ (List.getElem_mem hi)
    · right
      simpa only [mem_vars] using active hs ho hg' hw
  · intro g hg g' hg' he hne
    simpa only [mem_vars] using different_cells (X := X) S hs ho (mem_grid.mp hg)
      (mem_grid.mp hg') he hne (fun d hd => ⟨(h d hd).1,nd d hd⟩)

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.choose_frame
