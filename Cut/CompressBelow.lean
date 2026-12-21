import Cut.CompressCan

/-!
Expose the ordinary child lists of an omitted forest. A child
with a child of its own can be separated together with any
chosen descendant edge, leaving three smaller forests.
-/

namespace Cut.Compress

open G57 List

variable {V : Type*}

inductive Below (R : Rooting V) : V → List V → Prop
  | none {z} : Below R z []
  | cons {z x us vs} (e : R.parent x = z) (u : Below R x us) (v : Below R z vs) :
    Below R z ((x::us) ++ vs)

namespace Below

variable {R : Rooting V} {z : V} {xs : List V}

theorem flatten (a : Root.Forest V) (h : a.under R.parent z) :
    ∃ ys : List V, ys.Perm a.verts ∧ Below R z ys := by
  induction a generalizing z with
  | empty => exact ⟨[],Perm.refl [],.none⟩
  | half x a ih =>
    obtain ⟨ys,p,e⟩ := ih h.2
    exact ⟨x::ys,p.cons _,by simpa using Below.cons h.1 e .none⟩
  | twins x y a b r ih jh kh =>
    obtain ⟨ys,p,e⟩ := ih h.2.2.1
    obtain ⟨zs,q,f⟩ := jh h.2.2.2.1
    obtain ⟨ws,t,g⟩ := kh h.2.2.2.2
    refine ⟨_,?_,.cons h.1 e (.cons h.2.1 f g)⟩
    rw [cons_append,cons_append,Root.Forest.verts,append_assoc]
    exact (perm_middle.trans ((p.append (q.append t)).cons _)).cons _

theorem peel (a : Below R z xs) (ne : xs ≠ []) :
    ∃ x us vs, xs = ((x::us) ++ vs) ∧ R.parent x = z ∧ Below R x us ∧ Below R z vs := by
  cases a with
  | none => exact (ne rfl).elim
  | cons h u v => exact ⟨_,_,_,rfl,h,u,v⟩

theorem deep (a : Below R z xs) :
    (∀ x ∈ xs, R.parent x = z) ∨
    ∃ y w us vs ts, xs.Perm (y::w::(us ++ (vs ++ ts))) ∧ R.parent y = z ∧
      R.parent w = y ∧ Below R z us ∧ Below R y vs ∧ Below R w ts := by
  classical
  induction a with
  | none => exact Or.inl (by simp)
  | @cons z x ls rs h u v _ ih =>
    by_cases ne : ls = []
    · subst ls
      rcases ih with ok | ⟨y,w,us,vs,ts,pm,e,f,b,c,d⟩
      · exact Or.inl (forall_mem_cons.mpr ⟨h,ok⟩)
      right
      refine ⟨y,w,([x] ++ us),vs,ts,?_,e,f,.cons h .none b,c,d⟩
      rw [perm_iff_count]
      intro i
      have := pm.count_eq i
      simp only [count_cons,count_append,count_nil] at this ⊢
      omega
    obtain ⟨w,ts,vs,eq,e,tw,tv⟩ := u.peel ne
    right
    refine ⟨x,w,rs,vs,ts,?_,h,e,v,tv,tw⟩
    rw [eq,perm_iff_count]
    intro i
    simp only [count_cons,count_append]
    omega

open Restore.Signed

theorem leaf_pairs (a : ∀ x ∈ xs, R.parent x = z) (even : 2 ∣ xs.length) :
    Can R z xs .last ∧ Ready R z xs := by
  induction xs using List.twoStepInduction with
  | nil => exact ⟨Can.empty,Ready.empty⟩
  | singleton x => simp at even
  | cons_cons x y xs ih =>
    obtain ⟨h,hh⟩ := forall_mem_cons.mp a
    obtain ⟨k,b⟩ := forall_mem_cons.mp hh
    have e : 2 ∣ xs.length := by simp at even; omega
    obtain ⟨u,v⟩ := ih b e
    have last : Can R z [x,y] .last := ⟨_,_,Perm.refl _,Names.twins h k⟩
    have zero : Can R z [x,y] .zero :=
      Can.fork (m := .zero) (Can.seed Can.empty h) (Can.seed Can.empty k)
    have reg : Can R z [x,y] .regular := Can.paired Can.empty Can.empty h k
    exact ⟨Can.fork last u,Ready.append ⟨zero,reg⟩ v⟩

theorem leaf_short (a : ∀ x ∈ xs, R.parent x = z) : Can R z xs .short := by
  by_cases even : 2 ∣ xs.length
  · simpa using Can.fork (m := .short) (leaf_pairs a even).1 Can.empty
  cases xs with
  | nil => exact Can.empty
  | cons x xs =>
    obtain ⟨h,b⟩ := forall_mem_cons.mp a
    have e : 2 ∣ xs.length := by rw [length_cons] at even; omega
    exact (Can.fork (m := .short) (leaf_pairs b e).1 (Can.quarter Can.empty h)).perm
      perm_append_comm

#print axioms deep

end Below
end Cut.Compress
