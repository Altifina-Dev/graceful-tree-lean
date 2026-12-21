import Cut.RootBlocks

/-!
Expose the initial three edges and the first block. The start of
that block has a high label and can accept any outstanding debt.
-/

namespace Cut.Root

open G57 List

variable {V : Type*}

structure Scaffold (V : Type*) where
  pilot : V
  loan : V
  top : V
  others : List V
  first : Block V
  after : List (Block V)

namespace Scaffold

def opening (S : Scaffold V) := S.pilot :: S.others ++ [S.loan,S.top]
def blocks (S : Scaffold V) := S.first :: S.after
def core (S : Scaffold V) := S.opening ++ S.blocks.flatMap Block.nodes

structure Valid (S : Scaffold V) (R : Rooting V) : Prop where
  outline : Outline R S.core
  initial : R.parent S.pilot = R.root ∧ R.parent S.loan = S.pilot ∧ R.parent S.top = S.loan
  at_root : ∀ x ∈ S.others, R.parent x = R.root
  firstStart : S.first.start = S.top
  ordered : run R S.opening S.blocks
  triples : 3 ∣ S.after.length

end Scaffold

variable [Fintype V] (R : Rooting V)

theorem split_tree : (∃ f, Realizes R f) ∨ ∃ S : Scaffold V, S.Valid R := by
  classical
  by_cases h : short R (children R) 15
  · exact Or.inl (child_label R (h.raise (by decide)))
  have exp : Exposed R (children R) :=
    ⟨Finset.nodup_toList _,by simp [mem_children],fun _ hx he => (mem_children R).mpr ⟨hx,he⟩⟩
  obtain ⟨v,ys,hy,len⟩ := exp.step h
  rcases ys with _ | ⟨x,_ | ⟨y,zs⟩⟩
  · simp at len
  · simp at len
  have n : zs.length = 14 := by simp at len; omega
  obtain ⟨w,eq,hw⟩ := Block.make y n
  subst zs

  let others := (children R).erase v
  let xs := (v :: others) ++ [x,y]
  have perm : (v :: others).Perm (children R) := (perm_cons_erase hy.start).symm
  have pm : (xs ++ w.nodes).Perm (children R ++ (x :: y :: w.nodes)) := by
    simpa only [xs,append_assoc,cons_append,nil_append] using perm.append_right (x :: y :: w.nodes)
  have ex := hy.grow exp
  have hn := pm.nodup_iff.mpr ex.nd
  have he : R.root ∉ xs ++ w.nodes := fun hm => ex.exclude (pm.subset hm)
  have e : Exposed R xs :=
    ⟨(nodup_append.mp hn).1,fun hm => he (mem_append_left _ hm),
      fun z hz hp => mem_append_left _ (perm.symm.subset (exp.starts _ hz hp))⟩
  have a : Adds R xs w.start w.nodes := by
    refine ⟨by simp [xs,eq],by rw [eq]; exact hy.arc.2.2,
      fun hm => he (mem_append_right _ hm),?_⟩
    exact fun z hz hm => (nodup_append.mp hn).2.2 _ hm _ hz rfl
  obtain ⟨ws,ok,dvd,hs⟩ := (a.grow e).triples
  have h' := run_exposed (a.grow e) ok
  let S : Scaffold V := ⟨v,x,y,others,w,ws⟩
  have c : S.core = xs ++ w.nodes ++ ws.flatMap Block.nodes := by
    simp [Scaffold.core,Scaffold.blocks,Scaffold.opening,S,xs]
  refine Or.inr ⟨S,⟨by rw [c]; exact ⟨h'.nd,h'.exclude,h'.starts,hs⟩,
    ⟨((mem_children R).mp hy.start).2,hy.arc.1,hy.arc.2.1⟩,
    fun z hz => ((mem_children R).mp (perm.subset (mem_cons_of_mem _ hz))).2,
    eq,⟨a,ok⟩,dvd⟩⟩

#print axioms split_tree

end Cut.Root
