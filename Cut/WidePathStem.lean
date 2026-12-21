import Cut.WidePathStart
import Cut.JoinStemWalk

/-!
The endpoint extensions for the single connection. A stem starts on
the local X side precisely when b is true. Both cases end at mark zero.
-/

namespace Cut.Join.One

open List

variable {N k n₁ n₂ A F : ℕ}

structure AtEnd (u : Layout (2*k-1) N n₁ n₂ A 0) (s b : Bool) (F x : ℕ)
    (es : List Edge) : Prop where
  walk : Walk x (u.mark s 0) es
  length : es.length = 1+b.toNat
  paid : es.map gap = (used k F b).paid N s
  crossed : es.filter (missed u.cut) = []
  labels : (x :: es.map Prod.snd).Perm ((used k F b).labels u s)
  color : shade u.cut x = (if b then s else !s).toNat
  indices : offsets u s (used k F b) = [0]

theorem stem {n D R : ℕ} (a : Spec n D R k F)
    (u : Layout (2*k-1) N n₁ n₂ A 0) (s b : Bool)
    (x : u.U s = U k F) (y : u.V s = V F b) :
    ∃ i es, AtEnd u s b F i es := by
  have hk := a.plenty.1
  obtain ⟨le,_,_,_,_⟩ := a.room
  have hx : base k < u.U s := by rw [x,U]; omega
  have hm : mark k F < u.U s := by rw [x,U,mark]; omega
  have hy : base k+1 < u.V s := by
    have : b.toNat ≤ 1 := by cases b <;> decide
    rw [y,V]
    omega
  have orig : u.origin s = mark k F := by rw [Layout.origin,x,U,mark]; omega
  have name : u.mark s 0 = u.X s (mark k F) := by
    have h := u.rank s orig.le
    rw [orig,Nat.sub_self] at h
    exact h
  have inv : offsets u s (used k F b) = [0] := by cases b <;> simp [offsets,used,orig]
  cases b
  · have hy' : base k < u.V s := by omega
    obtain ⟨paid,cross⟩ := u.in_lists s hm hy'
    have h : (Grid.Vertex.mk s (!s) (base k)).fits u := by simp [Grid.Vertex.fits,hy']
    refine ⟨u.Y s (base k),[(u.Y s (base k),u.X s (mark k F))],
      by rw [name]; rfl,rfl,?_,?_,?_,?_,inv⟩
    · have eq := (gap_swap (u.X s (mark k F),u.Y s (base k))).trans paid
      exact congrArg (· :: []) eq
    · have eq := (missed_swap u.cut (u.X s (mark k F),u.Y s (base k))).trans cross
      exact filter_cons_of_neg (by simpa using eq)
    · exact Perm.swap _ _ _
    · simpa [Grid.Vertex.label] using Grid.shade_label h
  · obtain ⟨paid,cross⟩ := u.in_lists s hx hy
    obtain ⟨paid',cross'⟩ := u.in_lists s hm hy
    have h : (Grid.Vertex.mk s s (base k)).fits u := by simp [Grid.Vertex.fits,hx]
    refine ⟨u.X s (base k),[(u.X s (base k),u.Y s (base k+1)),
      (u.Y s (base k+1),u.X s (mark k F))],by rw [name]; rfl,rfl,?_,?_,?_,?_,inv⟩
    · have eq := (gap_swap (u.X s (mark k F),u.Y s (base k+1))).trans paid'
      exact congrArg₂ List.cons paid (congrArg (· :: []) eq)
    · have eq := (missed_swap u.cut (u.X s (mark k F),u.Y s (base k+1))).trans cross'
      rw [filter_cons_of_neg (by simp [cross]),filter_cons_of_neg (by simpa using eq)]
      rfl
    · exact (Perm.swap _ _ _).cons _
    · simpa [Grid.Vertex.label] using Grid.shade_label h

#print axioms stem

end Cut.Join.One
