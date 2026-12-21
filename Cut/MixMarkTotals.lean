import Cut.MixMarkCapacity
import Cut.MixCloseEdit

/-!
Test the total number of marks and the number of anchors in any
prefix. Their means come from the same row measure as the pending
windows. Each row contributes one anchor and three or six assets.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset MixDiffuse
open scoped Classical
noncomputable section

theorem asset_total (s : Finset Asset) (xs : List Asset) (sub : ∀ a ∈ xs, a ∈ s)
    (f : Asset → Prop) [DecidablePred f] :
    ∑ a ∈ s.filter f, (xs.map (fun x => hit (a = x))).sum =
      (xs.map (fun x => hit (f x))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))]
    congr 1
    have m := sub a List.mem_cons_self
    by_cases h : f a
    · rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨m,h⟩)]
      · simp [h]
      exact fun _ _ ne => hit_false ne
    rw [hit_false h]
    exact sum_eq_zero fun x hx => hit_false fun e => h (e ▸ (mem_filter.mp hx).2)

namespace Library
variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r)) (z : MixWeight.Tuple path → ℝ)

def available := univ.biUnion p.pool.store.book.goods

theorem row_mem {u : Row} (m : u ∈ (p.measure c z).ordinary ++ (p.measure c z).packet)
    {a : Asset} (h : a ∈ u.assets path) : a ∈ p.available := by
  have v : u ∈ allRows p.pool.store := by simpa [measure,reserve] using m
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp v
  exact mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨u,e,h⟩)⟩

theorem sum_freq (f : Asset → Prop) [DecidablePred f] :
    (∑ a ∈ p.available.filter f, p.freq c a) =
      (p.measure c z).rows (fun u => ((u.assets path).map (fun x => hit (f x))).sum) := by
  simp_rw [← p.projection c z]
  rw [interchange]
  exact (p.measure c z).rows_congr fun u m =>
    asset_total _ _ (fun _ h => p.row_mem c z m h) _

theorem total_freq :
    (∑ a ∈ p.available, p.freq c a) =
      (MixClose.width path:ℝ)*(p.measure c z).total := by
  have eq := p.sum_freq c z (fun _ => True)
  rw [filter_true] at eq
  rw [eq,MixWeight.Reserve.total,measure,row_measure,row_measure]
  have aux (u : Row) :
      ((u.assets path).map (fun _ => hit True)).sum = (MixClose.width path:ℝ) := by
    cases path <;> norm_num [Row.assets,MixClose.width,MixRepair.arity,MixRepair.steps]
  simp_rw [aux]
  have scalar (xs : List Row) (y : ℝ) : (xs.map (fun _ => y)).sum = (xs.length:ℝ)*y := by
    induction xs with
    | nil => simp
    | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,
        Nat.cast_one]; ring
  rw [scalar,scalar]
  ring

theorem head_freq :
    (∑ a ∈ MixClose.heads p.available, p.freq c a) = (p.measure c z).total := by
  have eq := p.sum_freq c z (fun a => MixClose.isHead a)
  unfold MixClose.heads MixWeight.Reserve.total
  rw [eq]
  apply MixWeight.Reserve.rows_congr
  intro u _
  cases path <;> simp [Row.assets,MixClose.isHead]

#print axioms total_freq
#print axioms head_freq

end Library
end
end Cut.MixMark
