import Cut.MixCloseStart

/-!
Insert one missing long edge. On a leaf only its new endpoint is
inserted, outside the middle interval. A path has two outside fees
in the reserve range and one long middle edge.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

structure LongStep (B C : Board T) (path : Bool) (w : Window T) (X S M j : ℕ)
    (marked : Finset Asset) : Prop where
  old : C.Extends B
  sound : C.Sound X S M
  add : C.P = B.P ∪ w.inside path
  paid : (M:ℤ)-j ∈ C.paid
  spent : Rise B.used C.used 5
  middle : path = false → C.midSpent M marked ⊆ B.midSpent M marked

variable {B : Board T} {w : Window T} {X S M j : ℕ} {x : ℤ}

theorem long_leaf (h : B.Sound X S M) (a : Waiting B false w)
    (anchor : B.p w.a = x) (bounds : EndsBound M j x)
    (fresh : far M j x ∉ B.labels) (no : (M:ℤ)-j ∉ B.paid)
    (marked : Finset Asset) :
    ∃ C, LongStep B C false w X S M j marked := by
  obtain ⟨_,_,_,cap,_,big,long⟩ := bounds
  have eq : B.neighbors w.x = {x} := by rw [a.neighbors,anchor]
  have pay : distance (far M j x) x = (M:ℤ)-j := by
    rw [distance,abs_eq_max_neg,far]
    omega
  have ok := h.put a.left_free (by omega) cap fresh (by rw [eq]; simpa [pay] using no)
    (by rw [eq,coe_singleton]; exact Set.injOn_singleton _ _)
  have ex := Board.put_extends a.left_free (far M j x)
  refine ⟨_,ex,ok,by simp [Board.put,Window.inside],?_,?_,?_⟩
  · rw [Board.put_paid a.left_free,eq,image_singleton,pay]
    simp
  · exact (Board.put_cost (k := 1) a.left_free _ (by rw [eq,card_singleton])).mono (by decide)
  · intro _
    exact Board.keep_middle a.left_free (by unfold midRange; omega)
      (by rw [eq]; simpa [pay] using long) marked

theorem long_path (h : B.Sound X S M) (a : Waiting B true w)
    (bounds : EndsBound M j x)
    (center : (Asset.anchor (B.p w.a) (B.p w.b)).Allowed true M)
    (ne : B.p w.a-x ≠ far M j x-B.p w.b)
    (fresh : x ∉ B.labels) (free : far M j x ∉ B.labels)
    (left : B.p w.a-x ∉ B.paid) (right : far M j x-B.p w.b ∉ B.paid)
    (no : (M:ℤ)-j ∉ B.paid) (marked : Finset Asset) :
    ∃ C, LongStep B C true w X S M j marked := by
  obtain ⟨lo,_,_,cap,sm,big,long⟩ := bounds
  simp only [Asset.Allowed,if_true] at center
  have ax : distance x (B.p w.a) = B.p w.a-x := by rw [distance,abs_eq_max_neg]; omega
  have yb : distance (far M j x) (B.p w.b) = far M j x-B.p w.b := by
    rw [distance,abs_eq_max_neg]
    omega
  have xy : distance (far M j x) x = (M:ℤ)-j := by rw [distance,abs_eq_max_neg,far]; omega
  have first := h.put a.left_free (z := x) (by omega) (by omega) fresh
    (by rw [a.neighbors]; simpa [ax] using left)
    (by rw [a.neighbors,coe_singleton]; exact Set.injOn_singleton _ _)
  let C := B.put w.x x
  have fy : far M j x ∉ C.labels := by
    rw [show C.labels = insert x B.labels from Board.put_labels a.left_free _]
    simp [free,show far M j x ≠ x by omega]
  have bills : C.paid = B.paid ∪ {B.p w.a-x} := by
    rw [show C.paid = _ from Board.put_paid a.left_free x,a.neighbors,image_singleton,ax]
  have near : C.neighbors w.y = {x,B.p w.b} := a.next_neighbors x
  have ay : w.y ∉ C.P := a.next_free
  have ok := first.put ay (by omega) cap fy
    (by rw [near,bills]; simp [xy,yb,no,right,ne.symm]; omega)
    (by
      rw [near]
      intro u hu v hv e
      simp at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [xy,yb] at e ⊢ <;> omega)
  have ex := (Board.put_extends ay (far M j x)).trans (Board.put_extends a.left_free x)
  refine ⟨_,ex,ok,?_,?_,?_,by simp⟩
  · change insert w.y (insert w.x B.P) = _
    ext
    simp [Window.inside,or_left_comm]
  · rw [Board.put_paid ay,near,image_insert,xy]
    simp
  · exact (Board.put_cost (k := 1) a.left_free x (by rw [a.neighbors,card_singleton])).trans
      (Board.put_cost (k := 2) ay _ (by rw [near]; exact (card_insert_le ..).trans (by simp)))

#print axioms long_path
#print axioms long_leaf

end
end Cut.MixClose
