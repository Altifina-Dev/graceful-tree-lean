import Cut.SiteInterface

/-!
Insert the omitted vertices and all remaining leaves into the
intervals left by the smaller tree. The population count follows
from the two exterior lists and the total parent demand.
-/

namespace Cut.Piles

open G57 Finset List Restore.Signed Compress
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {A B : Finset V} {χ : V → Bool}
    {T : Rooting B} {w x : B} {t : V → ℕ} {n : ℕ}

theorem insert_leaves (j : Result R A χ B T w x)
    (size : n = Fintype.card V + ∑ v ∈ A, t v)
    (placed : Exterior T x (A.subtype (· ∈ B)) (fun v => t v.val) (Fintype.card V) n) :
    Paid R A t n := by
  obtain ⟨I,a,Q,f,rs,m,hi,off,zone,plain,inj,wants,labels,fees,
    D,μ,q,S,b,E,G,c,stock⟩ := placed
  have tight := copies_restrict t j.sites
  have req := wants.length_eq
  have len := labels.length_eq
  have wide := card_le_univ B
  have same := tight.length_eq
  simp only [List.length_map,copies_length,List.length_append,length_toList,card_univ,
    Fintype.card_fin,Fintype.card_coe,line,List.length_range] at req len same
  have quota := stock.quota (a := a) (by rw [Fintype.card_coe]; omega)
  obtain ⟨jobs,valid,count,restore⟩ := j.plan I a Q f zone (by
    intro z hz
    exact plain z (fun h => hz (mem_subtype.mp h))) inj
  rw [← Fintype.card_coe] at count
  obtain ⟨L,ys,_run,pays,left,right⟩ := stock.fill a quota valid count
  obtain ⟨g,agree,lab,pay⟩ := restore L _run
  apply pay_integer g (rs ++ ys)
  · rw [List.map_append,pays]
    apply wants.symm.trans
    have e := tight.map g
    rw [List.map_map,show g ∘ Subtype.val = old f a Q from funext agree] at e
    exact e
  · rw [List.map_append]
    exact combine_columns lab left labels
  rw [List.map_append]
  exact combine_columns pay right fees

#print axioms insert_leaves

end Cut.Piles
