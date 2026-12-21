import Cut.RootShape

/-!
The recursive step for the short forests. Only the height of a
forest, and not the number of siblings, consumes powers of two.
-/

namespace Cut.Root.Forest

open List

variable {V : Type*} {a b c : Forest V} {n i h x y : ℕ} {us xs ys zs : List ℕ}

theorem Growable.half (u : V) (ok : a.Growable) : (half u a).Growable := by
  intro us n i h r room depth
  cases i with
  | zero => contradiction
  | succ i =>
    have hd := r.div
    rw [base_step] at hd
    obtain ⟨k,hk⟩ := hd
    rw [Nat.mul_assoc] at hk
    let x := base i*k
    have e : 2*x = h := hk.symm
    have hi := r.high
    rw [threshold_step] at hi
    have := threshold_pos n i
    have hp : 0 < x := by omega
    have nf : x ∉ us := fun hx => r.reserve x hx 1 le_rfl (Nat.succ_pos i) (by simpa using e.symm)
    have ready : Ready (x :: us) n i x :=
      ⟨nodup_cons.mpr ⟨nf,r.nd⟩,mem_cons_self,r.reserve.next e hp,
        by have := r.short; omega,by omega,dvd_mul_right _ _⟩
    obtain ⟨xs,g⟩ := ok ready (by simp only [verts,length_cons] at room ⊢; omega) depth
    refine ⟨x :: xs,?_,?_,?_,g.preserves.half e,?_⟩
    · simp [verts,g.size]
    · refine forall_mem_cons.mpr ⟨⟨hp,by omega⟩,?_⟩
      intro z hz
      have := g.bound z hz
      omega
    · have eq : (xs ++ x :: us).Perm ((x :: xs) ++ us) := by
        rw [perm_iff_count]
        intro z
        simp only [count_cons,count_append]
        omega
      exact eq.nodup g.nd
    · intro f p z hp hz he
      rw [under] at hp
      rw [verts,map_cons] at he ⊢
      obtain ⟨eq,hf⟩ := cons.inj he
      rw [hp.1,hz,eq,show Nat.dist x h = x by unfold Nat.dist; omega]
      exact (g.actual f p u hp.2 eq hf).cons x

theorem pair_actual {u v : V} (ha : a.Grown i x (x :: y :: us) xs)
    (hb : b.Grown i y (xs ++ x :: y :: us) ys)
    (hc : c.Grown (i+1) h (ys ++ (xs ++ x :: y :: us)) zs)
    (eq : x+y = h) :
    (twins u v a b c).pays h (x :: y :: (xs ++ ys ++ zs)) := by
  intro f p z hu hz he
  rw [under] at hu
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu
  simp only [verts,map_cons,map_append,cons.injEq] at he
  obtain ⟨eqx,eqy,he⟩ := he
  obtain ⟨hex,hz'⟩ := append_inj he (by simp [ha.size,hb.size])
  obtain ⟨hx',hy'⟩ := append_inj hex (by simp [ha.size])
  simp only [verts,map_cons,map_append,h₁,h₂,hz,eqx,eqy,
    show Nat.dist x h = y by unfold Nat.dist; omega,
    show Nat.dist y h = x by unfold Nat.dist; omega]
  have pay := ((ha.actual f p u h₃ eqx hx').append (hb.actual f p v h₄ eqy hy')).append
    (hc.actual f p z h₅ hz hz')
  exact ((pay.cons x).cons y).trans (Perm.swap _ _ _)

#print axioms Growable.half
#print axioms pair_actual

theorem Growable.twins (u v : V) (oa : a.Growable) (ob : b.Growable) (oc : c.Growable) :
    (twins u v a b c).Growable := by
  intro us n i h r room depth
  cases i with
  | zero => contradiction
  | succ i =>
    rw [shallow] at depth
    simp only [verts,length_cons,length_append] at room
    have hh := r.high
    have trial := threshold_trial (b := i) (us := us) (n := n) (by omega)
    obtain ⟨x,lo,hi,hx,fr⟩ :=
      pair_fresh us (show 0 < base i by unfold base; positivity) (trial.trans hh)
    let y := h-x
    have eq : x+y = h := by unfold y; omega
    have hy : base i ∣ y :=
      Nat.dvd_sub ((dvd_mul_left _ 2).trans (show 2*base i ∣ h by rw [← base_step]; exact r.div)) hx
    have bound := r.short
    have xmem : x ∈ [x,y] := by simp
    have ymem : y ∈ [x,y] := by simp
    have ap : Apart x y := (pairwise_cons.mp fr.inside).1 _ (by simp [y])
    have hn : (x :: y :: us).Nodup := by
      exact nodup_append.mpr ⟨fr.unique,r.nd,fun _ ha _ hb => (fr.clear _ ha _ hb).ne⟩
    rw [threshold_step] at hh
    have ra : Ready (x :: y :: us) n i x :=
      ⟨hn,mem_cons_self,Hold.fresh xmem (by omega) (by omega) fr,by omega,by omega,hx⟩
    obtain ⟨xs,ga⟩ := oa ra (by simp only [length_cons]; omega) depth.1
    have xa := ga.size
    have rb : Ready (xs ++ x :: y :: us) n i y :=
      ⟨ga.nd,mem_append_right _ (by simp),ga.preserves y (by simp) i (by omega)
        (Hold.fresh ymem (by omega) (by omega) fr) (apart_remote ap.symm (by omega)),
        by omega,by omega,hy⟩
    obtain ⟨ys,gb⟩ := ob rb (by simp only [length_append,length_cons]; omega) depth.2.1
    have yb := gb.size
    have preserve (z) (hz : z ∈ us) (j) (hj : j ≤ 64) (hold : Hold z j us) :
        Hold z j (ys ++ (xs ++ x :: y :: us)) := by
      have m : z ∈ x :: y :: us := by simp [hz]
      apply gb.preserves z (mem_append_right _ m) j hj
      · apply ga.preserves z m j hj
        · exact hold.transfer hj fr hz
        · exact apart_remote (fr.clear x xmem _ hz).symm (by omega)
      · exact apart_remote (fr.clear y ymem _ hz).symm (by omega)
    have rc : Ready (ys ++ (xs ++ x :: y :: us)) n (i+1) h :=
      ⟨gb.nd,by simp [r.mem],preserve _ r.mem _ (by omega) r.reserve,bound,r.high,r.div⟩
    obtain ⟨zs,gc⟩ := oc rc (by simp only [length_append,length_cons]; omega) depth.2.2
    have perm : (zs ++ (ys ++ (xs ++ x :: y :: us))).Perm ((x :: y :: (xs ++ ys ++ zs)) ++ us) := by
      rw [perm_iff_count]
      intro z
      simp only [count_cons,count_append]
      omega
    refine ⟨_,?_,?_,perm.nodup gc.nd,?_,pair_actual ga gb gc eq⟩
    · simp [verts,xa,yb,gc.size]
    · simp only [forall_mem_cons,forall_mem_append]
      refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨?_,?_⟩,gc.bound⟩
      · intro w hw
        have := ga.bound w hw
        omega
      · intro w hw
        have := gb.bound w hw
        omega
    · intro z hz j hj hold remote
      exact (gc.preserves z (by simp [hz]) j hj (preserve z hz j hj hold) remote).mono
        perm.symm.subset

theorem grow (a : Forest V) : a.Growable := by
  induction a with
  | empty => exact empty_ok
  | half x _ ih => exact ih.half x
  | twins x y _ _ _ a b r => exact a.twins x y b r

#print axioms grow


end Cut.Root.Forest
