import Cut.BoundaryFrame

/-!
Run down the outside vertices and assign one task at each eligible
site until the list is exhausted.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth List

variable {V C : Type*} {S k : ℤ} {xs : List Slot} {ys ds : List ℤ}
  {rs : List Leaf} {ts : List Task}

theorem assign_list [DecidableEq V] (sites : Finset V) {vs : List V} (nd : vs.Nodup)
    (le : ts.length ≤ (vs.filter (· ∈ sites)).length) :
    ∃ a : V → Option Task, vs.flatMap (fun x => (a x).toList) = ts ∧
      ∀ x u, a x = some u → x ∈ sites := by
  induction vs generalizing ts with
  | nil =>
    have : ts = [] := by simpa using le
    exact ⟨fun _ => none,by simp [this],by simp⟩
  | cons x vs ih =>
    obtain ⟨fresh,nd⟩ := nodup_cons.mp nd
    rw [filter_cons] at le
    have place (y : Option Task) (us : List Task) (split : ts = y.toList ++ us)
        (hit : ∀ u, y = some u → x ∈ sites)
        (fit : us.length ≤ (vs.filter (· ∈ sites)).length) :
        ∃ a : V → Option Task, (x::vs).flatMap (fun z => (a z).toList) = ts ∧
          ∀ z u, a z = some u → z ∈ sites := by
      obtain ⟨a,ok,good⟩ := ih nd fit
      let g (z : V) := if z = x then y else a z
      have tail : vs.flatMap (fun z => (g z).toList) = us := by
        refine (flatMap_congr ?_).trans ok
        intro z hz
        have ne : z ≠ x := by rintro rfl; exact fresh hz
        simp [g,ne]
      refine ⟨g,?_,?_⟩
      · rw [flatMap_cons,tail,split]
        simp [g]
      · intro z u hu
        unfold g at hu
        split at hu
        · subst z
          exact hit _ hu
        · exact good z u hu
    split at le
    · rename_i h
      cases ts with
      | nil => exact place none [] rfl (by simp) (by simp)
      | cons u ts =>
        rw [length_cons,length_cons] at le
        exact place (some u) ts rfl (fun _ _ => of_decide_eq_true h) (by omega)
    · exact place none ts rfl (by simp) le

theorem assign [Fintype V] (sites : Finset V) (le : ts.length ≤ sites.card) :
    ∃ a : V → Option Task, (vertices V).flatMap (fun x => (a x).toList) = ts ∧
      ∀ x u, a x = some u → x ∈ sites := by
  classical
  have nd : (vertices V).Nodup := Finset.nodup_toList _
  have sub : sites.toList ⊆ (vertices V).filter (· ∈ sites) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_vertices _,decide_eq_true (Finset.mem_toList.mp hx)⟩
  have size := (subperm_of_subset (Finset.nodup_toList _) sub).length_le
  rw [Finset.length_toList] at size
  exact assign_list sites nd (le.trans size)

theorem Filling.attach [Fintype V] (p : Filling S xs ys ds rs ts) (a : Chosen k S)
    (small : (xs.length : ℤ) ≤ 3*S) (sites : Finset V)
    (remaining : k ≤ (sites.card : ℤ)+xs.length) (f : Frame V C)
    (old : ∀ x w, f.old x = some w → w ∈ xs.map (relative S)) :
    ∃ g : V → Option Task, AttachedTo {f with task := g} S xs ts ∧
      ∀ x u, g x = some u → x ∈ sites := by
  have := p.enough a small
  obtain ⟨g,eq,hit⟩ := assign (ts := ts) sites (by omega)
  exact ⟨g,⟨old,Perm.of_eq eq⟩,hit⟩

#print axioms Filling.attach

end Cut.Boundary
