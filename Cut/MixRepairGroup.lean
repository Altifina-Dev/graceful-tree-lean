import Cut.MixRepairReady

/-!
Group the terminals for counting only. Each group has one entry of
each type. Keeping the labels fixed while inserting the assigned
positive lengths makes the parity contribution of the group explicit.
-/

namespace Cut.MixRepair
open Rotation Rotation.Point List

def totalError (path : Bool) (js : List Port) :=
  if path then err path js first + err path js middle + err path js last
  else err path js first

def Assigned (path : Bool) (M : ℤ) (xs : List Asset) :=
  ∃ js, EqualCounts path js ∧ (∀ z ∈ js, Good path M z) ∧
    (js.map (actual path M)).Perm xs ∧ totalError path js%2 = bitSum path xs%2

def points (M a x y : ℤ) : Pot
  | p => 0
  | q => a-centerA M
  | r => x-centerX M
  | t => y-centerY M

def amounts (d i j : ℤ) (e : Edge) := if e = first then d else if e = middle then i else j

variable {path : Bool} {M a b x y d i j : ℤ} {xs ys : List Asset}

theorem bit_perm (path : Bool) (p : xs.Perm ys) : bitSum path xs = bitSum path ys :=
  (p.map _).sum_eq

theorem Assigned.perm (h : Assigned path M xs) (p : xs.Perm ys) : Assigned path M ys := by
  obtain ⟨js,eq,good,per,par⟩ := h
  exact ⟨js,eq,good,per.trans p,par.trans (by rw [bit_perm path p])⟩

theorem Assigned.empty (path : Bool) (M : ℤ) : Assigned path M [] := by
  refine ⟨[],⟨0,fun _ _ => rfl⟩,by simp,Perm.refl _,?_⟩
  cases path <;> rfl

theorem Assigned.append (h : Assigned path M xs) (g : Assigned path M ys) :
    Assigned path M (xs ++ ys) := by
  obtain ⟨js,eq,good,per,par⟩ := h
  obtain ⟨ks,f,v,p,b⟩ := g
  refine ⟨js ++ ks,eq.append f,forall_mem_append.mpr ⟨good,v⟩,?_,?_⟩
  · rw [map_append]
    exact per.append p
  · have total : totalError path (js ++ ks) = totalError path js + totalError path ks := by
      cases path <;> simp [totalError,err_append]
      omega
    rw [bit_append,total]
    omega

theorem group_leaf (anc : Movable false M (.anchor a b))
    (lab : Movable false M (.label x)) (fee : Movable false M (.length d)) :
    Assigned false M [.anchor a b,.label x,.length d] := by
  obtain ⟨u,beq⟩ := anc
  subst b
  obtain ⟨pos,good⟩ := fee
  let f := points M a x 0
  let g := amounts d 0 0
  have shape : edited false M f g = [atAnchor M a,Signed M first d,atLeaf M x] := by
    simp [edited,edges,three,atAnchor,atLeaf,anchorEdge,leafEdge,first,lengths,Signed,
      editAt,Rotation.read,col,points,f,g,amounts]
  refine ⟨_,edit_counts false M f g,?_,?_,?_⟩
  · rw [shape]
    simp only [forall_mem_cons]
    exact ⟨u,good _ (by decide),lab,by simp⟩
  · rw [shape,map_cons,map_cons,map_singleton,actual_signed (by decide : first ∈ lengths false),
      abs_of_pos pos]
    have aa : actual false M (atAnchor M a) = .anchor a a := by
      simp [actual,decode,atAnchor,anchorEdge]
    have xx : actual false M (atLeaf M x) = .label x := by simp [actual,decode,atLeaf,leafEdge]
    rw [aa,xx]
    exact (Perm.swap ..).cons _
  · change err false _ first%2 = _
    rw [edit_error M f g (by decide : first ∈ lengths false)]
    simp [bitSum,Asset.bit,f,g,amounts,signedValue,first,signedCenter,Rotation.read,col,points]
    omega

theorem group_path (anc : Movable true M (.anchor a b)) (xx : Movable true M (.label x))
    (yy : Movable true M (.label y)) (dd : Movable true M (.length d))
    (ii : Movable true M (.length i)) (jj : Movable true M (.length j)) :
    Assigned true M [.anchor a b,.label x,.label y,.length d,.length i,.length j] := by
  obtain ⟨u,rfl⟩ := anc
  obtain ⟨px,_⟩ := xx
  obtain ⟨_,py⟩ := yy
  obtain ⟨hd,gd⟩ := dd
  obtain ⟨hi,gi⟩ := ii
  obtain ⟨hj,gj⟩ := jj
  let f := points M a x y
  let g := amounts d i j
  have shape : edited true M f g =
      [atAnchor M a,atX M x,atY M y,Signed M first d,Signed M middle i,Signed M last j] := by
    simp [edited,edges,six,atAnchor,atX,atY,anchorEdge,xEdge,yEdge,first,middle,last,lengths,
      Signed,editAt,Rotation.read,col,points,f,g,amounts]
  refine ⟨_,edit_counts true M f g,?_,?_,?_⟩
  · rw [shape]
    simp only [forall_mem_cons]
    exact ⟨u,px,py,gd _ (by decide),gi _ (by decide),gj _ (by decide),by simp⟩
  · rw [shape,map_cons,map_cons,map_cons,map_cons,map_cons,map_singleton,
      actual_signed (by decide : first ∈ lengths true),
      actual_signed (by decide : middle ∈ lengths true),
      actual_signed (by decide : last ∈ lengths true),abs_of_pos hd,abs_of_pos hi,abs_of_pos hj]
    have aa : actual true M (atAnchor M a) = .anchor a (a+gap M) := by
      simp [actual,decode,atAnchor,anchorEdge,gap]
      omega
    have ax : actual true M (atX M x) = .label x := by simp [actual,decode,atX,xEdge]
    have ay : actual true M (atY M y) = .label y := by simp [actual,decode,atY,yEdge]
    rw [aa,ax,ay]
    exact Perm.refl _
  · have sum := gap_sum M f
    simp only [totalError,if_true,edit_error M f g (by decide : first ∈ lengths true),
      edit_error M f g (by decide : middle ∈ lengths true),
      edit_error M f g (by decide : last ∈ lengths true)]
    have gf : g first = d := rfl
    have gm : g middle = i := rfl
    have gl : g last = j := rfl
    rw [gf,gm,gl]
    simp [bitSum,Asset.bit]
    omega

#print axioms group_leaf
#print axioms group_path

end Cut.MixRepair
