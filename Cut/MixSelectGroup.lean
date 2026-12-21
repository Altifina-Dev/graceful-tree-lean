import Cut.MixSelectViews

/-!
Select whole outcomes, projecting grouped contacts to their two
entries. The input bounds count individual demand including the
grouped uses. The probability calculation subtracts those uses
on both sides before running the selection.
-/

namespace Cut.MixSelect
open MixMenu Pick MixMark Finset
open scoped Classical
noncomputable section

universe v g r i a b s j

theorem grouped (width d k m group block : ℕ) (C ε : ℝ) (nn : 0 ≤ C) (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ {V : Type v} {G : Type g} {R : Type r} {I : Type i} {A : Type a}
      {B : Type b} {S : Type s} {J : Type j}
      [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype I] [Inhabited A]
      [Fintype G] [Fintype B] [Fintype S]
      (P : Rows (V ⊕ G) R) (p : Bundle I A G V B S)
      (js : Finset J) (a : J → R → ℝ) (ys : Finset ((I → A) → ℝ)),
    P.Narrow width → Bounded d p.uses → Bounded group p.groups →
    (∀ i, (univ.filter fun g => p.extra.block g = i).card ≤ block) →
    (∀ v, P.demand (.inl v) + ∑ g ∈ p.through v, p.extra.demand g ≤
      prob (menus p.old) (p.accept v)) →
    (∀ g, P.demand (.inr g) ≤ p.extra.demand g) → P.Light η →
    (∀ j ∈ js, ∀ e ∈ P.rows, |a j e| ≤ C) → Uniform m ys →
    Fintype.card V + Fintype.card G ≤ n →
    Fintype.card I + (Fintype.card G + Fintype.card B) ≤ n →
    js.card + ys.card ≤ n^k →
    ∃ x ∈ (menus p.old).supp, ∃ L : List R,
      (∀ e ∈ L, e ∈ P.rows ∧ ∀ v ∈ physical p P e, p.accept v x) ∧
      L.Pairwise (fun e f => Disjoint (physical p P e) (physical p P f)) ∧
      (∀ j ∈ js, |(L.map (a j)).sum - P.total (a j)| ≤ ε*n) ∧
      Tracks (menus p.old) ys (ε*n) x := by
  obtain ⟨η,hη,n₀,g⟩ := select.{max v g,r,max i g b,max a s,j}
    width (Bundle.bound d group block) k m C ε nn pos
  refine ⟨η,hη,n₀,?_⟩
  intro n hn V G R I A B S J _ _ _ _ _ _ _ _ P p js a ys size simple few blocks raw
    charged light costs uni ob nm num
  obtain ⟨x,hx,L,choice,scores,counts⟩ := g n hn P (together p) js a
    (project (G ⊕ B) (Option S) ys) size (p.bounded simple few blocks)
    (p.fits P.demand raw charged) light costs (project_stable uni)
    (by simpa only [Fintype.card_sum] using ob) (by simpa only [Fintype.card_sum] using nm)
    ((Nat.add_le_add_left (project_size _) _).trans num)
  exact ⟨first x,(keep_left p.old p.extra.laws).supp_view hx,L,use_entry p P choice,
    disjoint_entries p P choice,scores,project_back p counts⟩

#print axioms grouped

end
end Cut.MixSelect
