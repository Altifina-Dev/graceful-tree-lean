import Cut.DoubleInterface
import Cut.PileAssemble

/-!
The bare path has no other retained vertices. Put its ends at 0
and 1. With j leaves at 1 the middle goes at j+2, so the two path
edges account for the lengths j+1 and j+2. The remaining labels
above this interval go to zero.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List Twin
open scoped Classical

private theorem binary (ps : List ℕ) (h : ∀ i ∈ ps, i = 0 ∨ i = 1) :
    ∃ j a : ℕ, (replicate j 1 ++ replicate a 0).Perm ps := by
  induction ps with
  | nil => exact ⟨0,0,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,a,rest⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rcases h p List.mem_cons_self with rfl | rfl
    · exact ⟨j,a+1,perm_middle.trans (rest.cons _)⟩
    · exact ⟨j+1,a,rest.cons _⟩

private theorem bare_prefix (j : ℕ) :
    ([0,1,j+2] ++ range' 2 j).Perm (List.range (j+3)) ∧
    ([0,j+1,j+2] ++ range' 1 j).Perm (List.range (j+3)) := by
  have lab : List.range (j+2) = [0,1] ++ range' 2 j := by rw [range_eq_range']; rfl
  have pay : List.range (j+1) = [0] ++ range' 1 j := by rw [range_eq_range']; rfl
  constructor
  · rw [List.range_succ,lab,perm_iff_count]
    intro x
    simp only [count_append,count_cons,count_nil]
    omega
  · rw [List.range_succ,List.range_succ,pay,perm_iff_count]
    intro x
    simp only [count_append,count_cons,count_nil]
    omega

private theorem bare_rows (j a : ℕ) :
    ∃ rs : List Row, (rs.map Row.p).Perm (replicate j 1 ++ replicate a 0) ∧
      ([0,1,j+2] ++ rs.map Row.x).Perm (List.range (j+3+a)) ∧
      ([0,j+1,j+2] ++ rs.map Row.pay).Perm (List.range (j+3+a)) := by
  let ys := (range' 1 j).map (fun i => Row.mk 1 (i+1))
  have p : ys.map Row.p = replicate j 1 := by simp [ys,Function.comp_def,map_const']
  have x : ys.map Row.x = range' 2 j := by
    unfold ys
    rw [List.map_map]
    exact (range'_succ_left (s := 1) (n := j) (step := 1)).symm
  have pay : ys.map Row.pay = range' 1 j := by
    simp [ys,Function.comp_def,Row.pay,Nat.dist]
  obtain ⟨zs,ph,xh,dh⟩ := at_zero (range' (j+3) a)
  rw [length_range'] at ph
  obtain ⟨first,second⟩ := bare_prefix j
  have full : List.range (j+3+a) = List.range (j+3) ++ range' (j+3) a := by
    rw [List.range_add,range'_eq_map_range]
  refine ⟨ys ++ zs,?_,?_,?_⟩
  · rw [List.map_append,p]
    exact ph.append_left _
  · rw [List.map_append,x,← List.append_assoc,full]
    exact first.append xh
  · rw [List.map_append,pay,← List.append_assoc,full]
    exact second.append dh

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {K : Finset V}

theorem bare (b : Prune T R K) {u v : K} (ne : u ≠ v)
    (bare : Double.Bare b.core (fun x => ∃ y ∈ removed K, b.up y = x) u v)
    (base : b.core.root = u)
    (small : ∀ w : K, b.core.graph.Adj u w → b.core.graph.Adj w v →
      ∀ x : K, x = u ∨ x = v ∨ x = w) :
    Graceful T := by
  obtain ⟨w,uw,wv,_,ends⟩ := bare
  have pu : b.core.parent u = u := by rw [← base,b.core.fixed]
  have pw : b.core.parent w = u :=
    (b.core.adj_iff.mp uw).2.resolve_left (by rw [pu]; exact uw.ne)
  have pv : b.core.parent v = w :=
    (b.core.adj_iff.mp wv).2.resolve_left (by rw [pw]; exact ne)
  have all : (univ : Finset K).toList.Perm [u,v,w] := by
    have nd : [u,v,w].Nodup := by simp [ne,uw.ne,wv.ne.symm]
    apply (perm_ext_iff_of_nodup (nodup_toList _) nd).mpr
    intro x
    simpa using small w uw wv x
  let g (x : K) := if x = v then 1 else 0
  obtain ⟨j,a,requests⟩ := binary (b.asks g) (by
    intro i hi
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
    unfold g
    split <;> simp)
  have total : Fintype.card V = j+3+a := by
    have core := all.length_eq
    simp only [length_toList,card_univ,length_cons,length_nil] at core
    have piles := requests.length_eq
    simp only [Prune.asks,length_map,length_append,length_replicate] at piles
    have := removed_size K
    omega
  let f (x : K) := if x = u then 0 else if x = v then 1 else j+2
  have fu : f u = 0 := if_pos rfl
  have fv : f v = 1 := by simp [f,ne.symm]
  have fw : f w = j+2 := by simp [f,uw.ne.symm,wv.ne]
  have unchanged : b.asks g = b.asks f := by
    apply List.map_congr_left
    intro y hy
    rcases ends (b.up y) ⟨y,hy,rfl⟩ with e | e <;> simp [e,g,ne,fu,fv]
  have vert : (univ.toList.map f).Perm [0,1,j+2] := by
    simpa only [List.map_cons,List.map_nil,fu,fv,fw] using all.map f
  have edge : (univ.toList.map (dist b.core f)).Perm [0,j+1,j+2] := by
    have d := all.map (dist b.core f)
    have du : dist b.core f u = 0 := by simp [dist,pu]
    have dv : dist b.core f v = j+1 := by rw [dist,pv,fv,fw,Nat.dist]; omega
    have dw : dist b.core f w = j+2 := by rw [dist,pw,fw,fu,Nat.dist]; omega
    simpa only [List.map_cons,List.map_nil,du,dv,dw] using d
  obtain ⟨rs,ps,labels,lengths⟩ := bare_rows j a
  apply b.assemble f rs
  · rw [← unchanged]
    exact ps.trans requests
  · rw [total]
    exact (vert.append_right _).trans labels
  · rw [total]
    exact (edge.append_right _).trans lengths

#print axioms bare

end Cut.Piles
