import Cut.MixDiffuseResult
import Cut.MixMarkSafe

namespace Cut.MixMark
open MixRepair MixMenu MixDiffuse Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M : ℤ}

theorem distinct_assets {xs : List Asset} (h : Legal path M xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons]
    refine ⟨?_,ih (h.sublist (List.sublist_cons_self ..))⟩
    intro m
    have same {f : Asset → List ℤ} (q : ((a :: xs).flatMap f).Nodup) :
        f a = [] := by
      by_contra e
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ e
      rw [List.flatMap_cons] at q
      exact (List.nodup_append.mp q).2.2 x hx x (List.mem_flatMap.mpr ⟨_,m,hx⟩) rfl
    have l := same h.labels
    have r := same h.lengths
    cases a <;> cases path <;> simp [Asset.labels,Asset.lengths] at l r

variable {X : Type*} [Fintype X] {d : ℕ} (p : Store path X d)

omit [Fintype X] in
theorem contents_sum (f : Asset → ℝ) (i : X) :
    ((p.rows i).map (fun r => ((r.assets path).map f).sum)).sum =
      ((p.assets i).map f).sum := by
  unfold Store.assets inventory
  generalize p.rows i = ys
  induction ys with
  | nil => simp
  | cons x ys ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem hit_count {xs : List Asset} (nd : xs.Nodup) (a : Asset) :
    (xs.map (fun x => hit (a = x))).sum = hit (a ∈ xs) := by
  rw [← List.sum_toFinset _ nd]
  by_cases h : a ∈ xs
  · rw [sum_eq_single_of_mem a (List.mem_toFinset.mpr h)]
    · simp [h]
    exact fun _ _ he => hit_false he.symm
  rw [hit_false h]
  exact sum_eq_zero fun x hx => hit_false fun e => h (e.symm ▸ List.mem_toFinset.mp hx)

theorem matched (c : Rates (Store.volume d)) {z : MixWeight.Tuple path → ℝ}
    (good : ∀ i, Legal path M (p.assets i)) (y : Asset) :
    (reserve p (c.θ+c.ψ) z).rows
      (fun r => ((r.assets path).map (fun x => hit (y = x))).sum) =
      prob (Pick.menus (p.book.laws c)) (p.book.marked c y) := by
  rw [p.expectation c,row_measure,computed]
  apply congrArg ((c.θ+c.ψ) * ·)
  apply sum_congr rfl
  intro i _
  rw [contents_sum,hit_count (distinct_assets (good i))]

#print axioms matched

end
end Cut.MixMark
