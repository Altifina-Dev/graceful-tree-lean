import Cut.DoubleShift

/-!
For adjacent parents contract their edge. Leave the old zero on u,
raise v to P, and recover all displaced lengths by reflection.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

variable {A : Rooting V} {r : V → V} {g : V → ℕ}

theorem adjacent (one : Root.Principle.{u}) (size : Root.Λ*Fintype.card V ≤ D)
    (large : 4*D < P) (edge : R.graph.Adj u₀ v) : Restored R a u₀ v D P := by
  classical
  obtain ⟨A,root,eq⟩ := Rooting.exists_graph R.isTree v
  let r (x : V) := if x = u₀ then v else x
  have ne := edge.ne
  have rv : r v = v := if_neg ne.symm
  have ru : r u₀ = v := if_pos rfl
  have proj : Collapse A r := by
    refine ⟨by rw [root,rv],?_,?_⟩
    · intro x
      by_cases h : x = u₀
      · rw [h,ru,rv]
      · simp [r,h]
    · intro x
      by_cases h : x = u₀
      · exact .inl (by rw [h,ru,root])
      · exact .inr (.inl (if_neg h))
  obtain ⟨f,small⟩ := reduce one proj size
  have hz : f u₀ = 0 := (small.zero proj).mpr (ru.trans root.symm)
  have old : f v = 0 := root ▸ small.root
  let g (x : V) := if x = v then P else f x
  have gu : g u₀ = 0 := (if_neg ne).trans hz
  have gv : g v = P := if_pos rfl
  have inj : Function.Injective g := by
    intro x y he
    have low (x) (hx : x ≠ v) : g x ≤ D := by simpa [g,hx] using small.limit x
    by_cases h : x = v
    · by_contra hn
      have := low y (show y ≠ v by exact fun e => hn (h.trans e.symm))
      rw [h,gv] at he
      omega
    by_cases h' : y = v
    · have := low x h
      rw [h',gv] at he
      omega
    rw [show g x = f x from if_neg h,show g y = f y from if_neg h',small.fiber] at he
    unfold r at he
    split_ifs at he <;> grind
  have bands : Bands A g D P 0 := by
    intro x
    by_cases h : x = v
    · exact .inr (.inl (h ▸ gv))
    · exact .inl (by simpa [g,h] using small.limit x)
  have shift (x) : g x = f x ∨ g x = P+f x := by
    by_cases h : x = v
    · right; rw [h,gv,old,add_zero]
    · exact .inl (if_neg h)
  refine restore size gu gv inj ?_ ?_ ?_
  · intro x _
    by_cases h : x = v
    · right; rw [h,gv]; omega
    · exact .inl (by simpa [g,h] using small.limit x)
  · intro x
    rcases bands x with h|h|h|⟨h,_⟩ <;> omega
  · intro x
    by_cases h : x = v
    · rw [h,gv]; exact Paid.edge edge (by rw [gu,gv]; simp [Nat.dist])
    rw [show g x = f x from if_neg h]
    apply Paid.change eq
    exact small.recover large bands (fun i _ _ => ⟨shift i,shift _,fun _ _ => Paid.zero,
      fun _ _ => Paid.zero⟩) x

#print axioms adjacent

end Cut.Double
