import Cut.PrepareWindow

/-!
Derive the width and moment hypotheses at a proper intermediate site
from the actual counts and endpoint positions of the free prefixes.
The comparison lists are common to all sites.
-/

namespace Cut.Opening.Prepare
open List Exchange

structure Interior (G : Goal) (j : Site) : Prop where
  ranks : Prefix j
  ends : Last j
  count : (j.x.filter (· < j.t)).length = j.b
  xSub : j.x ⊆ G.x
  ySub : j.y ⊆ G.y
  zSub : j.z ⊆ G.sums
  xLow : ∀ a ∈ G.x, a ∉ j.x → j.t ≤ a
  yLow : ∀ a ∈ G.y, a ∉ j.y → j.t ≤ a+j.e
  zLow : ∀ a ∈ G.sums, a ∉ j.z → 2*j.t ≤ a+j.e
  choice : ∃ n c, Scale (widthAt j.t G.x G.y G.sums) j.w n j.a c j.e j.t 0 ∧
    j.l+c = j.w

private theorem remainder {xs ys : List ℕ}
    (hd : xs.Nodup) (hs : xs ⊆ ys) (hy : ys.Nodup) :
    ∃ zs, ys.Perm (xs ++ zs) ∧ zs.Nodup ∧ ∀ i ∈ zs, i ∈ ys ∧ i ∉ xs := by
  obtain ⟨mid,hm,hu⟩ := subperm_of_subset hd hs
  obtain ⟨zs,hh⟩ := hu.exists_perm_append
  have hp := hh.trans (hm.append_right _)
  have he := nodup_append.mp (hp.nodup hy)
  exact ⟨zs,hp,he.2.1,fun i hi =>
    ⟨hp.symm.subset (mem_append_right _ hi),fun hit => he.2.2 i hit i hi rfl⟩⟩

namespace Interior
variable {G : Goal} {i j : Site} (h : Interior G j)
    {B D N r q : ℕ} {s : Boundary} {moved core x y z : List ℕ}

include h

theorem trialRanks (hl : j.l ≤ j.t) :
    ∃ old extra, TrialRanks j.t j.l j.e ⟨j.x,j.y,j.z,[],j.marks⟩ old extra [] := by
  let old := j.x.filter (· < j.t)
  let extra := j.x.filter (fun i => !(decide (i < j.t)))
  have split : (old ++ extra).Perm j.x := filter_append_perm _ _
  have hn := split.length_eq
  have ho : old.length = j.b := h.count
  rw [length_append,ho,h.ranks.sizeX] at hn
  have len : extra.length = j.l := by omega
  have high : ∀ i ∈ extra, j.t ≤ i := by
    intro i hi
    have := (mem_filter.mp hi).2
    simpa using this
  refine ⟨old,extra,hl,split.symm,h.ranks.distinctX,h.ranks.distinctY,h.ranks.clean,len,
    fun _ hi => le_of_lt (of_decide_eq_true (mem_filter.mp hi).2),high,?_,
    h.ranks.upperY,h.ranks.upperZ,?_,?_,h.ends.size,h.ends.distinct,rfl,
    by simp,by simp,h.ends.band⟩
  · intro i hi
    have ge := high i hi
    have hit := h.ends.cover i (mem_filter.mp hi).1 (by omega)
    have he := h.ends.band i hit
    rw [h.ends.size] at he
    omega
  · change j.x.length = j.y.length+j.l
    rw [h.ranks.sizeX,h.ranks.sizeY]
  · change j.z.length = 2*j.y.length
    rw [h.ranks.sizeZ,h.ranks.sizeY]

theorem tails (hg : G.simple) :
    ∃ xs ys zs, Tails j.t j.e ⟨j.x,j.y,j.z,[],j.marks⟩ G.x G.y G.sums xs ys zs [] := by
  obtain ⟨xs,px,_,fx⟩ := remainder h.ranks.distinctX h.xSub hg.1
  obtain ⟨ys,py,hy,fy⟩ := remainder h.ranks.distinctY h.ySub hg.2.1
  obtain ⟨zs,pz,hz,fz⟩ := remainder h.ranks.clean h.zSub hg.2.2.1
  refine ⟨xs,ys,zs,px,py,by rw [append_nil]; exact pz,le_rfl,?_,?_,?_,hy,hz⟩
  · exact fun i hi => h.xLow i (fx i hi).1 (fx i hi).2
  · exact fun i hi => h.yLow i (fy i hi).1 (fy i hi).2
  · exact fun i hi => h.zLow i (fz i hi).1 (fz i hi).2

theorem width (hg : G.simple) (a : Prefix i) (gap : Gap B D N r q i j)
    (d : Between i j x y z) (st : State i s moved core) (small : 20*j.a ≤ q)
    (large : 8*r ≤ j.a) :
    LocalWidth s (i.strip j r q x y z) j.marks j.u j.a j.e := by
  have ha := gap.arriving
  obtain ⟨old,extra,ranks⟩ := h.trialRanks (by omega)
  obtain ⟨xs,ys,zs,tails⟩ := h.tails hg
  obtain ⟨n,c,scale,len⟩ := h.choice
  have eq : (i.strip j r q x y z).step s j.marks = ⟨j.x,j.y,j.z,[],j.marks⟩ := by
    simp only [Site.strip,Strip.step,st.x,st.y,st.z,st.held,d.xRanks,d.yRanks,d.payments]
  refine ⟨j.t,j.l,j.w,n,c,old,extra,[],G.x,G.y,G.sums,xs,ys,zs,[],
    gap.window a h.ranks d h.ends st small large,?_,?_,?_,len,?_⟩
  · rwa [eq]
  · rwa [eq]
  · rw [st.held]
    exact scale
  · unfold Site.u
    omega

#print axioms width

end Interior
end Cut.Opening.Prepare
