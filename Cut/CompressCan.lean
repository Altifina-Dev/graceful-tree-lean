import Cut.CompressForest

/-!
The names of a forest may be read in any order compatible with
its chosen program. The list records only which vertices to use.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

def Can (R : Rooting V) (z : V) (xs : List V) (m : Mode) :=
  ∃ (r : Forest m) (ys : List V), ys.Perm xs ∧ Names R z ys r

namespace Can

variable {R : Rooting V} {z x y w : V} {xs ys zs : List V} {m : Mode}

theorem empty : Can R z [] m := ⟨.empty,[],.refl _,Names.empty⟩

theorem perm (u : Can R z xs m) (pm : xs.Perm ys) : Can R z ys m := by
  obtain ⟨s,t,p,h⟩ := u
  exact ⟨s,t,p.trans pm,h⟩

theorem fork (u : Can R z xs m.closed) (v : Can R z ys m) : Can R z (xs ++ ys) m := by
  obtain ⟨s,t,p,h⟩ := u
  obtain ⟨r,l,q,g⟩ := v
  exact ⟨_,_,p.append q,h.fork g⟩

theorem fresh (u : Can R z xs .regular) : Can R z xs .fresh := by
  simpa using Can.fork (m := .fresh) u empty

theorem seed (u : Can R x xs .fresh) (h : R.parent x = z) : Can R z (x::xs) .zero := by
  obtain ⟨s,t,p,g⟩ := u
  exact ⟨_,_,p.cons _,g.seed h⟩

theorem half (u : Can R x xs .short) (h : R.parent x = z) : Can R z (x::xs) .fresh := by
  obtain ⟨s,t,p,g⟩ := u
  exact ⟨_,_,p.cons _,g.half h⟩

theorem quarter (u : Can R x xs .last) (h : R.parent x = z) : Can R z (x::xs) .short := by
  obtain ⟨s,t,p,g⟩ := u
  exact ⟨_,_,p.cons _,g.quarter h⟩

theorem paired (u : Can R x xs .fresh) (v : Can R y ys .fresh)
    (h : R.parent x = z) (k : R.parent y = z) :
    Can R z ((x::xs) ++ (y::ys)) .regular := by
  obtain ⟨s,t,p,a⟩ := u
  obtain ⟨r,l,q,b⟩ := v
  refine ⟨_,_,?_,a.paired b h k⟩
  rw [cons_append]
  exact (((p.append q).cons y).trans perm_middle.symm).cons _

theorem three (u : Can R x xs .fresh) (v : Can R y ys .fresh) (j : Can R w zs .fresh)
    (h : R.parent x = z) (k : R.parent y = x) (l : R.parent w = y) :
    Can R z (x::y::w::(xs ++ (ys ++ zs))) .regular := by
  obtain ⟨s,t,p,a⟩ := u
  obtain ⟨r,r',q,b⟩ := v
  obtain ⟨e,i,o,c⟩ := j
  exact ⟨_,_,(((p.append (q.append o)).cons _).cons _).cons _,a.three b c h k l⟩

end Can

def Ready (R : Rooting V) (z : V) (xs : List V) :=
  Can R z xs .zero ∧ Can R z xs .regular

namespace Ready

variable {R : Rooting V} {z : V} {xs ys : List V}

theorem empty : Ready R z [] := ⟨Can.empty,Can.empty⟩

theorem append (u : Ready R z xs) (v : Ready R z ys) : Ready R z (xs ++ ys) :=
  ⟨Can.fork u.1 v.1,Can.fork u.2 v.2⟩

theorem perm (u : Ready R z xs) (pm : xs.Perm ys) : Ready R z ys :=
  ⟨u.1.perm pm,u.2.perm pm⟩

end Ready

#print axioms Can.paired
#print axioms Can.three

end Cut.Compress
