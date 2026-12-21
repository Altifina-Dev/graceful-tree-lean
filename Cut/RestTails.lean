import Cut.RestRemaining

/-!
The comparison lists for the width are the original free lists, even
after reservations. The omitted payments are charged separately.
-/

namespace Cut.Opening.Prepare.Rest
open List Exchange

variable {G A : Goal} {i j : Cutoff} {s : Boundary} {B D N r q n c : ℕ}
    {x y z held marks : List ℕ}

theorem Remaining.tails (rem : Remaining G A j.t held.length)
    (test : j.Local A) (simple : A.simple) (orig : G.simple) (sorted : Sorted A) :
    let a := j.site A
    ∃ xs ys zs reserved, Tails j.t j.e ⟨a.x,a.y,a.z,held,marks⟩
      G.x G.y G.sums xs ys zs reserved := by
  intro a
  obtain ⟨xs,px,_,fx⟩ := rem.x
  obtain ⟨ys,py,_,fy⟩ := rem.y
  obtain ⟨zs,pz,num⟩ := rem.z
  obtain ⟨_,ly,_,lz,_⟩ := test.bounds simple
  have rank := test.rank
  refine ⟨A.x.drop (j.b+j.l) ++ xs,A.y.drop j.b ++ ys,A.sums.drop (2*j.b),zs,
    ?_,?_,?_,num,?_,?_,?_,?_,?_⟩
  · change G.x.Perm (A.x.take (j.b+j.l) ++ (A.x.drop (j.b+j.l) ++ xs))
    rw [← append_assoc,take_append_drop]
    exact px.symm
  · change G.y.Perm (A.y.take j.b ++ (A.y.drop j.b ++ ys))
    rw [← append_assoc,take_append_drop]
    exact py.symm
  · change G.sums.Perm (A.sums.take (2*j.b) ++ (A.sums.drop (2*j.b) ++ zs))
    rw [← append_assoc,take_append_drop]
    exact pz.symm
  · intro v hv
    rcases mem_append.mp hv with h|h
    · exact before_drop sorted.x (show before j.t A.x ≤ j.b+j.l by omega) v h
    exact fx v h
  · intro v hv
    rcases mem_append.mp hv with h|h
    · have := before_drop sorted.y ly v h
      omega
    exact (fy v h).trans (Nat.le_add_right _ _)
  · intro v hv
    have := before_drop sorted.z lz v hv
    omega
  · have h := py.symm.nodup orig.2.1
    rw [← take_append_drop j.b A.y,append_assoc] at h
    exact h.of_append_right
  · exact simple.2.2.1.drop

theorem Remaining.width (rem : Remaining G A j.t s.held.length)
    (test : j.Local A) (simple : A.simple) (orig : G.simple) (sorted : Sorted A)
    (a : Prefix (i.site A)) (st : State (i.site A) s)
    (gap : Gap B D N r q (i.site A) (j.site A))
    (d : Between (i.site A) (j.site A) x y z)
    (small : 20*j.a ≤ q) (large : 8*r ≤ j.a) (count : s.held.length ≤ j.e)
    (sc : Scale (widthAt j.t G.x G.y G.sums) j.w n j.a c j.e j.t s.held.length)
    (choice : j.l+c = j.w) :
    let l := i.site A
    let m := j.site A
    ∃ ms, s.held.length+ms.length = 2*j.l ∧
      LocalWidth s (l.strip m r q x y z) ms m.u j.a j.e := by
  intro l m
  have b := test.ranks simple sorted
  have last := test.last simple sorted
  obtain ⟨dummy,ms,p,len,win⟩ := window gap a b d last st small large count
  have markCount : s.held.length+ms.length = 2*j.l := by
    rw [← len,← length_append,← p.length_eq]
    exact last.size
  have cut : ((j.site A).x.filter (· < (j.site A).t)).length = (j.site A).b := by
    change before j.t (A.x.take (j.b+j.l)) = j.b
    have := test.rank
    rw [before_prefix sorted.x (by omega),this]
  have sub : s.held ⊆ m.x := by
    intro v hv
    exact d.xRanks ▸ mem_append_left _ (st.sub (mem_append_left _ hv))
  obtain ⟨old,extra,tr⟩ := ranks b last cut gap.arriving.1 sub p len
  obtain ⟨xs,ys,zs,res,ta⟩ := rem.tails (marks := ms) test simple orig sorted
  have eq : (l.strip m r q x y z).step s ms = ⟨m.x,m.y,m.z,s.held,ms⟩ := by
    simp only [m,Site.strip,Strip.step,st.x,st.y,st.z,d.xRanks,d.yRanks,d.payments]
  refine ⟨ms,markCount,j.t,j.l,j.w,n,c,old,extra,dummy,G.x,G.y,G.sums,xs,ys,zs,res,
    win,?_,?_,sc,choice,?_⟩
  · rw [eq]; exact tr
  · rw [eq]; exact ta
  · have := gap.arriving.1
    change m.u+m.l+2*m.e = m.t
    change m.l+2*m.e ≤ m.t at this
    unfold Site.u
    omega

#print axioms Remaining.width

end Cut.Opening.Prepare.Rest
