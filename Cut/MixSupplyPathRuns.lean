import Cut.MixSupplyPaths
import Cut.MixSupplyStraight

/-!
Between two consecutive sites the core consists of degree-two
vertices. Index each possible run by its lower site, with an empty
run allowed when the parent is itself a site.
-/

namespace Cut.MixSupply.Tree
open G57 Finset
open scoped Classical

variable (T : Tree)

noncomputable def lane := T.core \ T.sites

theorem root_site : T.R.root ∈ T.sites := T.base_sites (mem_insert_self _ _)

theorem parent_up (x : T.V) (j : ℕ) : T.up (T.R.parent x) j = T.up x (j+1) :=
  Function.iterate_succ_apply _ _ _ |>.symm

theorem next_site (x : T.V) : ∃ j : ℕ, T.up x (j+1) ∈ T.sites := by
  induction x using WellFounded.induction (measure T.R.depth).wf with
  | h x ih =>
    by_cases h : x = T.R.root
    · exact ⟨0,by rw [h,T.up_succ,T.up_zero,T.R.fixed]; exact T.root_site⟩
    obtain ⟨k,hk⟩ := ih (T.R.parent x) (T.R.fall x h)
    exact ⟨k+1,by rw [← T.parent_up]; exact hk⟩

noncomputable def run (x : T.V) := Nat.find (T.next_site x)

theorem run_end (x : T.V) : T.up x (T.run x + 1) ∈ T.sites :=
  Nat.find_spec (T.next_site x)

theorem active (x : T.V) (i : ℕ) (h : i < T.run x) :
    T.up x (i+1) ∈ T.lane := by
  apply mem_sdiff.mpr
  constructor
  · rw [T.up_succ]
    exact T.parent_core
  exact Nat.find_min (T.next_site x) h

theorem unique_run {x y : T.V} (hx : x ∈ T.sites) (hy : y ∈ T.sites)
    {i j : ℕ} (a : i ≤ T.run x) (b : j ≤ T.run y)
    (e : T.up x i = T.up y j) : x = y ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨e,rfl⟩
    | succ j =>
      have away := (mem_sdiff.mp (T.active y j b)).2
      rw [T.up_zero] at e
      exact (away (e ▸ hx)).elim
  | succ i ih =>
    have lane := T.active x i a
    have away := (mem_sdiff.mp lane).2
    cases j with
    | zero =>
      rw [T.up_zero] at e
      exact (away (e.symm ▸ hy)).elim
    | succ j =>
      have nr : T.up x (i+1) ≠ T.R.root := fun g => away (g.symm ▸ T.root_site)
      have cmp := T.down_unique nr (T.path_degree lane).1.le (T.up_succ x i).symm
        ((T.up_succ y j).symm.trans e.symm)
      obtain ⟨p,q⟩ := ih (by omega) (by omega) cmp
      exact ⟨p,by omega⟩

theorem run_cover {y : T.V} (hy : y ∈ T.lane) :
    ∃ x ∈ T.sites, ∃ i < T.run x, T.up x (i+1) = y := by
  let M := ∑ z, T.R.depth z
  have bound (z : T.V) : T.R.depth z ≤ M :=
    single_le_sum (f := T.R.depth) (fun _ _ => Nat.zero_le _) (mem_univ z)
  induction y using WellFounded.induction (measure (fun z => M-T.R.depth z)).wf with
  | h y ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T.down T.core y).card by
      rw [(T.path_degree hy).2]; decide)
    obtain ⟨core,e⟩ := T.mem_down.mp hz
    have away := (mem_sdiff.mp hy).2
    by_cases site : z ∈ T.sites
    · refine ⟨z,site,0,?_,e⟩
      by_contra! h
      have g := T.run_end z
      rw [show T.run z = 0 by omega,T.up_succ,T.up_zero,e] at g
      contradiction
    have nr : z ≠ T.R.root := fun g => site (g.symm ▸ T.root_site)
    have less := T.R.fall z nr
    rw [e] at less
    have := bound z
    obtain ⟨x,m,i,le,f⟩ := ih z (show M-T.R.depth z < M-T.R.depth y by omega)
      (mem_sdiff.mpr ⟨core,site⟩)
    refine ⟨x,m,i+1,?_,by rw [T.up_succ,f,e]⟩
    by_contra! h
    have g := T.run_end x
    rw [show T.run x = i+1 by omega,T.up_succ,f,e] at g
    contradiction

#print axioms run_cover
#print axioms unique_run

end Cut.MixSupply.Tree
