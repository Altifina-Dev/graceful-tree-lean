import Cut.MixClosePending

/-!
Selected row scores count objects of the selected components
without repetition. This applies to the full orders, the pending
windows and the paid edges.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixPlace (Choice Setting)
open MixMenu (hit)
open scoped Classical
noncomputable section

variable {V J C W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] {path : Bool}
    {M K : ℕ} {P : MixWeight.Plan V J C W path} {s : Setting P I M K}
    {l : List (Choice V C W)} {marked : Finset Asset}

theorem choices_unique (ok : s.sheet.Good s.zero marked l) :
    (l.map Sigma.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact ok.2.imp (fun {_ _} a => a.1)

theorem choices_sum (ok : s.sheet.Good s.zero marked l) (f : Choice V C W → ℝ) :
    (l.map f).sum = ∑ i ∈ (Picks.fromList P l).kept, f ⟨i,(Picks.fromList P l).data i⟩ := by
  change _ = ∑ i ∈ (l.map Sigma.fst).toFinset, _
  rw [List.sum_toFinset _ (choices_unique ok),List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro e he
  rw [Function.comp_apply,Picks.data_eq ok he]

theorem choices_count {α : Type*} (ok : s.sheet.Good s.zero marked l)
    (U : Finset α) (who : α → C) (parts : C → Finset α)
    (part : ∀ i x, x ∈ parts i ↔ x ∈ U ∧ who x = i)
    (test : α → MixWeight.Result V W → Prop) :
    (l.map (fun e => ∑ x ∈ parts e.1, hit (test x e.2))).sum =
      ((U.filter (fun x => who x ∈ (Picks.fromList P l).kept ∧
        test x ((Picks.fromList P l).data (who x)))).card:ℝ) := by
  let t := Picks.fromList P l
  have peq (i : C) : parts i = U.filter (fun x => who x = i) := by
    ext x
    rw [part,mem_filter]
  rw [choices_sum ok]
  simp only [peq,sum_filter]
  rw [sum_comm]
  have eq (x : α) : ∑ i ∈ t.kept, (if who x = i then hit (test x (t.data i)) else 0) =
      if who x ∈ t.kept ∧ test x (t.data (who x)) then (1:ℝ) else 0 := by
    rw [sum_ite_eq]
    by_cases h : who x ∈ t.kept <;> simp [h,hit]
  rw [sum_congr rfl (fun x _ => eq x),← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem choices_vertices (ok : s.sheet.Good s.zero marked l) :
    (l.map (fun e => ((P.block e.1).card:ℝ))).sum =
      (((univ : Finset V).filter (fun x => P.L.comp x ∈ (Picks.fromList P l).kept)).card:ℝ) := by
  simpa only [MixWeight.Plan.block,MixMenu.hit_true trivial,sum_const,nsmul_eq_mul,mul_one,and_true]
    using choices_count ok univ P.L.comp P.block (fun _ _ => by simp [P.mem_block]) (fun _ _ => True)

theorem choices_pending (ok : s.sheet.Good s.zero marked l) (T : ℤ → Prop) :
    (l.map (fun e => ∑ w ∈ P.windows e.1, hit (P.afterPending w T e.2))).sum =
      ((univ.filter (fun w => (Picks.fromList P l).Wait w ∧
        T ((Picks.fromList P l).label (P.first w)))).card:ℝ) := by
  rw [choices_count ok univ (fun w => P.L.comp (P.first w)) P.windows
    (fun _ _ => by simp [P.mem_windows]) (fun w => P.afterPending w T)]
  congr 2
  apply filter_congr
  intro w _
  simp only [MixWeight.Plan.afterPending,Picks.Wait,Picks.label,and_assoc]

theorem choices_paid (ok : s.sheet.Good s.zero marked l) (j : ℕ) :
    (l.map (fun e => ∑ g ∈ P.arcs e.1, hit (P.newHigh j g e.2))).sum =
      ((P.s.filter (fun g => (Picks.fromList P l).Paid g ∧
        MixWeight.High P.d.H j (g.read (Picks.fromList P l).label))).card:ℝ) := by
  rw [choices_count ok P.s (fun g => P.L.comp g.left) P.arcs
    (fun _ _ => P.mem_arcs) (fun g => P.newHigh j g)]
  congr 2
  apply filter_congr
  intro g hg
  rw [Picks.Paid,Picks.local_read _ hg,MixWeight.Plan.newHigh]
  tauto

#print axioms choices_pending
#print axioms choices_paid

end
end Cut.MixClose
