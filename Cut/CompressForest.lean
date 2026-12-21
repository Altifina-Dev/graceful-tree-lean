import Cut.CompressBase

/-!
Attach names to the instructions of a signed forest. In this part
the child order agrees exactly with the directed edge list.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

def Reads (g : V → ℤ) (a Q : ℤ) (xs : List V) (L : List Edge) :=
  xs.map g = L.map (Edge.atLabel a Q)

theorem Reads.split {g : V → ℤ} {a Q : ℤ} {xs ys : List V} {A B : List Edge}
    (h : Reads g a Q (xs ++ ys) (A ++ B)) (size : A.length = xs.length) :
    Reads g a Q xs A ∧ Reads g a Q ys B := by
  unfold Reads at *
  rw [map_append,map_append] at h
  exact List.append_inj h (by simp [size])

def Names (R : Rooting V) (z : V) (xs : List V) {m : Mode} (r : Forest m) : Prop :=
  r.size = xs.length ∧ ∀ {p L}, Realized r p L → ∀ (g : V → ℤ) a Q,
    g z = p.label a Q → Reads g a Q xs L → xs.map (cost R g) = L.map (Edge.length a Q)

namespace Names

variable {R : Rooting V} {z x y w : V} {xs ys zs : List V} {m : Mode}

theorem empty : Names R z [] (Forest.empty (m := m)) := by
  refine ⟨rfl,?_⟩
  intro p L r
  cases r
  intros
  rfl

theorem fork {s : Forest m.closed} {t : Forest m} (u : Names R z xs s)
    (v : Names R z ys t) : Names R z (xs ++ ys) (.fork s t) := by
  refine ⟨by rw [Forest.size,u.1,v.1,length_append],?_⟩

  intro p L r g a Q head read
  cases r with
  | fork i j =>
    obtain ⟨rx,ry⟩ := read.split (i.size.trans u.1)
    rw [map_append,map_append,u.2 i g a Q head rx,v.2 j g a Q head ry]

theorem seed {s : Forest .fresh} (u : Names R x xs s) (h : R.parent x = z) :
    Names R z (x::xs) (.seed s) := by
  refine ⟨by rw [Forest.size,u.1,length_cons,Nat.add_comm],?_⟩
  intro p L r g a Q head read
  cases r with
  | seed i =>
    obtain ⟨gx,rx⟩ := cons.inj read
    rw [map_cons,u.2 i g a Q gx rx]
    simp only [cost,h,head,gx,singletonEdge,cons_append,nil_append,map_cons,Edge.length]

theorem half {s : Forest .short} (u : Names R x xs s) (h : R.parent x = z) :
    Names R z (x::xs) (.half s) := by
  refine ⟨by rw [Forest.size,u.1,length_cons,Nat.add_comm],?_⟩
  intro p L r g a Q head read
  cases r with
  | half _ i =>
    obtain ⟨gx,rx⟩ := cons.inj read
    rw [map_cons,u.2 i g a Q gx rx]
    simp only [cost,h,head,gx,singletonEdge,cons_append,nil_append,map_cons,Edge.length]

theorem quarter {s : Forest .last} (u : Names R x xs s) (h : R.parent x = z) :
    Names R z (x::xs) (.quarter s) := by
  refine ⟨by rw [Forest.size,u.1,length_cons,Nat.add_comm],?_⟩
  intro p L r g a Q head read
  cases r with
  | quarter _ i =>
    obtain ⟨gx,rx⟩ := cons.inj read

    rw [map_cons,u.2 i g a Q gx rx]
    simp only [cost,h,head,gx,singletonEdge,cons_append,nil_append,map_cons,Edge.length]

theorem twins (h : R.parent x = z) (k : R.parent y = z) : Names R z [x,y] .twins := by
  refine ⟨rfl,?_⟩
  intro p L r g a Q head read
  cases r
  simp only [Reads,pair,map_cons,map_nil,cons.injEq,and_true] at read
  simp only [pair,map_cons,map_nil,cost,h,k,read.1,read.2,head,Edge.length]

theorem paired {s t : Forest .fresh} (u : Names R x xs s) (v : Names R y ys t)
    (h : R.parent x = z) (k : R.parent y = z) :
    Names R z (x::y::(xs ++ ys)) (.pair s t) := by
  refine ⟨by simp only [Forest.size,u.1,v.1,length_cons,length_append]; omega,?_⟩
  intro p L r g a Q head read
  cases r with
  | pair i j =>
    rename_i c A B
    rw [append_assoc] at read ⊢
    obtain ⟨gx,rest⟩ := cons.inj read
    obtain ⟨gy,tail⟩ := cons.inj rest
    have read' : Reads g a Q (xs ++ ys) (A ++ B) := tail
    obtain ⟨rx,ry⟩ := read'.split (i.size.trans u.1)
    rw [map_cons,map_cons,map_append,u.2 i g a Q gx rx,v.2 j g a Q gy ry]
    simp only [pair,map_cons,cost,h,k,head,gx,gy,cons_append,nil_append,Edge.length,map_append]


theorem three {s t r : Forest .fresh} (u : Names R x xs s) (v : Names R y ys t)
    (j : Names R w zs r) (h : R.parent x = z) (k : R.parent y = x) (l : R.parent w = y) :
    Names R z (x::y::w::(xs ++ (ys ++ zs))) (.path s t r) := by
  refine ⟨by simp only [Forest.size,u.1,v.1,j.1,length_cons,length_append]; omega,?_⟩
  intro p L rs g a Q head read
  cases rs with
  | path i m n =>
    rename_i c A B C
    simp only [append_assoc] at read ⊢
    obtain ⟨gx,rest⟩ := cons.inj read
    obtain ⟨gy,tail⟩ := cons.inj rest
    obtain ⟨gw,last⟩ := cons.inj tail
    have read' : Reads g a Q (xs ++ (ys ++ zs)) (A ++ (B ++ C)) := last
    obtain ⟨rx,ryz⟩ := read'.split (i.size.trans u.1)
    obtain ⟨ry,rz⟩ := ryz.split (m.size.trans v.1)
    rw [map_cons,map_cons,map_cons,map_append,map_append,
      u.2 i g a Q gx rx,v.2 m g a Q gy ry,j.2 n g a Q gw rz]
    simp only [path,map_cons,cost,h,k,l,head,gx,gy,gw,cons_append,nil_append,Edge.length,map_append]
    rfl

#print axioms paired
#print axioms three

end Names
end Cut.Compress
