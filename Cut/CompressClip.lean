import Cut.CompressBelow

/-!
A previously retained vertex only accepts complete pairs, or a
three-edge path, when its coordinate is nonzero. Keep at most
one child and one grandchild to meet this condition.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

abbrev Roots (V : Type*) := List (V × List V)

def branches (rs : Roots V) := rs.flatMap Prod.snd

structure Clip (R : Rooting V) (z : V) (xs main : List V) (rs : Roots V) : Prop where
  cover : (rs.map Prod.fst ++ (main ++ branches rs)).Perm xs
  center : Ready R z main
  extra : ∀ t ∈ rs, Ready R t.1 t.2
  above : ∀ x ∈ rs.map Prod.fst, R.parent x ∈ z :: rs.map Prod.fst
  count : rs.length ≤ 2

variable {R : Rooting V} {z x : V} {xs ys us : List V} {rs : Roots V}

theorem Clip.trivial (h : Ready R z xs) : Clip R z xs xs [] :=
  ⟨by simp [branches],h,by simp,by simp,show 0 ≤ 2 by decide⟩

theorem Clip.attach (h : Clip R z xs ys rs) (u : Ready R z us) :
    Clip R z (us ++ xs) (us ++ ys) rs := by
  refine ⟨?_,u.append h.center,h.extra,h.above,h.count⟩
  rw [append_assoc]
  exact (perm_append_comm_assoc ..).trans (h.cover.append_left us)

theorem clip_leaves (h : R.parent x = z) (u : ∀ y ∈ xs, R.parent y = x) :
    ∃ rs, Clip R z (x::xs) [] rs := by
  by_cases e : 2 ∣ xs.length
  · have p := (Below.leaf_pairs u e).2
    refine ⟨[(x,xs)],?_,Ready.empty,?_,?_,show 1 ≤ 2 by decide⟩

    · simp [branches]
    · simpa using p
    · simp [h]
  cases xs with
  | nil => exact (e (dvd_zero _)).elim
  | cons y ys =>
    obtain ⟨k,b⟩ := forall_mem_cons.mp u
    have ep : 2 ∣ ys.length := by rw [length_cons] at e; omega
    have p := (Below.leaf_pairs b ep).2
    refine ⟨[(x,ys),(y,[])],?_,Ready.empty,?_,?_,le_rfl⟩
    · simp [branches]
    · simp [p,Ready.empty]
    · simp [h,k]

theorem Below.options (c : Below R z xs) :
    Can R z xs .fresh ∧ ∃ main rs, Clip R z xs main rs := by
  induction xs using WellFounded.induction (measure List.length).wf generalizing z with
  | h xs ih =>
    cases c with
    | none => exact ⟨Can.empty,_,[],Clip.trivial Ready.empty⟩
    | @cons _ x ls more h u v =>
      have rec' {w : V} {ys : List V} (b : Below R w ys)
          (lt : ys.length < ls.length + more.length + 1) :=
        ih ys (show ys.length < ((x::ls) ++ more).length by
          simp only [length_append,length_cons]; omega) b
      have ax := (rec' u (by omega)).1
      have seed := ax.seed h
      by_cases end' : more = []
      · subst more
        rw [append_nil]
        rcases u.deep with flat | ⟨y,w,us,vs,ts,pm,k,l,bu,bv,bt⟩
        · obtain ⟨rs,g⟩ := clip_leaves h flat
          exact ⟨Can.half (leaf_short flat) h,_,rs,g⟩

        have eq := pm.length_eq
        simp only [length_cons,length_append] at eq
        have au := (rec' bu (by simp; omega)).1
        have av := (rec' bv (by simp; omega)).1
        have at' := (rec' bt (by simp; omega)).1
        have pr := (Can.three au av at' h k l).perm (pm.symm.cons _)
        exact ⟨pr.fresh,_,[],Clip.trivial ⟨seed,pr⟩⟩
      obtain ⟨y,ms,rs,e,k,b,d⟩ := v.peel end'
      have len := congrArg List.length e
      rw [length_append,length_cons] at len
      have ay := (rec' b (by omega)).1
      obtain ⟨rest,main,extra,clip⟩ := rec' d (by omega)
      have pr := Can.paired ax ay h k
      have zero := Can.fork (m := .zero) seed (ay.seed k)
      rw [e,← append_assoc]
      exact ⟨Can.fork pr rest,_,_,clip.attach ⟨zero,pr⟩⟩

#print axioms Below.options

end Cut.Compress
