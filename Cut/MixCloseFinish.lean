import Cut.MixCloseEdit

/-!
Numerical reserve to graceful labeling. The hypotheses here are on
the board after the last greedy insertion and before the windows are
filled. The original marks may include individual extra entries.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

structure Reserve (path : Bool) (M b : ℕ) (marked : Finset Asset) : Prop where
  legal : Legal path M marked.toList
  stock : ∃ (K : ℤ) (d : ℕ), ∃ owner pool active extras n,
    100000 ≤ K ∧ 100*K ≤ M ∧ 25*(M:ℤ) ≤ (d:ℤ)*K ∧
    Stock path M K owner pool active extras marked n ∧ budget d (extras.length+73*b)+b ≤ n

variable {T : Tree} {B : Board T} {path : Bool} {W : Finset (Window T)} {X S M : ℕ}
  {marked : Finset Asset} {e b : ℕ}

theorem Pending.finish (a : Pending B path W) (h : B.Sound X S M)
    (size : T.size = M+S+1) (full : B.P ∪ holes path W = univ)
    (long : B.Long M) (par : B.Parity path X S M) (res : Reserve path M b marked)
    (marks : anchors B path W ⊆ marked)
    (short : (heads marked).card ≤ W.card + e)
    (total : width path * W.card ≤ marked.card + e)
    (room : 3*e + 2*(B.spent marked).card ≤ b) : Graceful T.G := by
  obtain ⟨_,_,_,_,_,_,_,hk,hm,ratio,st,budget⟩ := res.stock
  have fit := (a.edit_size h size full res.legal marks short total).trans room
  have legal := a.legal_demand h long res.legal marks
  have law := a.demand_law h size full par
  have p := a.target_perm h
  obtain ⟨rows,out,ok⟩ := st.edit hk hm ratio fit budget (legal.perm p.symm) (law.perm p.symm)
  exact a.realize h size full ok (out.symm.nodup (nodup_toList _))
    ((Unspent.target B path W X S M).perm (out.trans p).symm)
    (fun w hw => out.symm.subset (mem_toList.mpr
      (mem_target.mpr (.inl (mem_image_of_mem _ hw)))))

#print axioms Pending.finish

end
end Cut.MixClose
