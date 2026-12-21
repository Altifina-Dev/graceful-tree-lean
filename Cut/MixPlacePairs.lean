import Cut.MixPlaceBoth

/-!
For a pair involving a component there is just one possible
component index in the sum. Two different components never occur
together. This accounts for all pairs in the table.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}
namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

variable {k n : ℕ} {η c : ℝ} {T : ℤ → Finset V}

theorem token (i : C) (o : s.Obj) (ne : o ≠ .inl (.inl i))
    (size : P.Bounded k) (cheap : 2*k*P.singleCost ≤ η) :
    s.sheet.mass (fun e => s.present (.inl (.inl i)) e.1 e.2 ∧ s.present o e.1 e.2) ≤ η := by
  refine (s.upper (fun x z => i = x ∧ s.present o x z)
    (fun _ _ _ _ h => ⟨(Order.mem_component _ _).mp h.1,h.2⟩)).trans ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · refine (P.component_numeric size i _ (s.value o) ?_).trans cheap
    rintro z m ⟨_,h⟩
    have num : s.Numeric o := by
      rcases o with (j|a)|g
      · exact False.elim (ne (congrArg (fun x => Sum.inl (Sum.inl x))
          ((Order.mem_component _ _).mp h)))
      · trivial
      trivial
    obtain ⟨t,a,b,_⟩ := s.witness num (valid P _ s.simple s.range m) h
    exact ⟨t,a,b⟩
  intro j _ nj
  simp [Plan.weight,nj.symm]

theorem light (rate : Rate P.d P.D (Fintype.card W) c)
    (size : P.Bounded k) (exc : s.Exceptions T) (small : ∀ a, (T a).card ≤ n)
    (cheap : 2*k*P.singleCost ≤ η) (joint : P.pairCost c k n ≤ η) : s.sheet.table.Light η := by
  apply s.sheet.light
  intro x y ne
  by_cases a : ∃ i, x = .inl (.inl i)
  · obtain ⟨i,rfl⟩ := a
    exact s.token i y ne size cheap
  by_cases b : ∃ i, y = .inl (.inl i)
  · obtain ⟨i,rfl⟩ := b
    exact (s.sheet.mono (fun _ _ h => h.symm)).trans (s.token i x ne.symm size cheap)
  have aux (o : s.Obj) (h : ¬∃ i, o = .inl (.inl i)) : s.Numeric o := by
    rcases o with (i|u)|g
    · exact False.elim (h ⟨i,rfl⟩)
    · trivial
    trivial
  exact (s.both rate size exc small (aux x a) (aux y b) ne).trans joint

#print axioms light

end Setting
end
end Cut.MixPlace
