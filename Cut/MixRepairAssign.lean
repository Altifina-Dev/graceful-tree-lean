import Cut.MixRepairGroup

/-!
Arbitrary internal labels and positive lengths may be assigned
successively. The first opening has already returned all remaining
assets to the smaller ranges.
-/

namespace Cut.MixRepair
open Rotation List

variable {path : Bool} {M : ℤ} {xs : List Asset} {as : List Ends} {ps ds : List ℤ}

theorem assets_append (as bs : List Ends) (ps qs ds es : List ℤ) :
    (assets as ps ds ++ assets bs qs es).Perm (assets (as ++ bs) (ps ++ qs) (ds ++ es)) := by
  simp only [assets,map_append]
  exact (shuffle ..).trans ((shuffle ..).append_right _)

private theorem group_one {ab : Ends} (np : ps.length = arity path)
    (nd : ds.length = steps path) (mov : ∀ a ∈ assets [ab] ps ds, Movable path M a) :
    Assigned path M (assets [ab] ps ds) := by
  obtain ⟨a,b⟩ := ab
  cases path
  · obtain _|⟨x,_|⟨_,_⟩⟩ := ps <;> try simp [arity] at np
    obtain _|⟨d,_|⟨_,_⟩⟩ := ds <;> try simp [steps] at nd
    exact group_leaf (mov _ (by simp [assets])) (mov _ (by simp [assets]))
      (mov _ (by simp [assets]))
  · obtain _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ := ps <;> try simp [arity] at np
    obtain _|⟨d,_|⟨i,_|⟨j,_|⟨_,_⟩⟩⟩⟩ := ds <;> try simp [steps] at nd
    exact group_path (mov _ (by simp [assets])) (mov _ (by simp [assets]))
      (mov _ (by simp [assets])) (mov _ (by simp [assets])) (mov _ (by simp [assets]))
      (mov _ (by simp [assets]))

private theorem assign_lists (np : ps.length = arity path * as.length)
    (nd : ds.length = steps path * as.length)
    (mov : ∀ a ∈ assets as ps ds, Movable path M a) :
    Assigned path M (assets as ps ds) := by
  induction as generalizing ps ds with
  | nil =>
    simp at np nd
    subst ps ds
    exact Assigned.empty _ _
  | cons ab as ih =>
    rw [length_cons,Nat.mul_succ] at np nd
    have split := assets_append [ab] as (ps.take (arity path)) (ps.drop (arity path))
      (ds.take (steps path)) (ds.drop (steps path))
    rw [take_append_drop,take_append_drop,singleton_append] at split
    have all := forall_mem_append.mp (fun _ hx => mov _ (split.subset hx))
    refine ((group_one ?_ ?_ all.1).append (ih ?_ ?_ all.2)).perm split <;>
      simp only [length_take,length_drop] <;> omega

theorem assign (h : Law path xs) (mov : ∀ a ∈ xs, Movable path M a) :
    ∃ js, EqualCounts path js ∧ (∀ z ∈ js, Good path M z) ∧
      (js.map (actual path M)).Perm xs ∧ CorrectParity path js := by
  have p := partition_assets xs
  have a := (assign_lists h.labels h.lengths (fun _ hx => mov _ (p.symm.subset hx))).perm p.symm
  obtain ⟨js,eq,valid,per,par⟩ := a
  refine ⟨js,eq,valid,per,?_⟩
  rw [h.parity] at par
  cases path <;> exact par

#print axioms assign

end Cut.MixRepair
