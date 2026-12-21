import Cut.MixCloseWaiting

/-!
Insert the interior of a single window. The same operation will
be used both for a missing long length and for a complete row
returned by the exact reserve.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def RowFits {T : Tree} (B : Board T) (path : Bool) (w : Window T) (u : Row) (M : ℕ) :=
  Asset.anchor u.a (if path then u.b else u.a) = w.anchor B path ∧
  u.Valid path M ∧ (∀ x ∈ supplied (u.assets path), x ∉ B.labels) ∧
  (∀ d ∈ fees (u.assets path), d ∉ B.paid)

structure Filled {T : Tree} (B C : Board T) (path : Bool) (w : Window T) (u : Row)
    (X S M : ℕ) : Prop where
  extendsB : C.Extends B
  sound : C.Sound X S M
  add : C.P = B.P ∪ w.inside path
  labels : C.labels = B.labels ∪ (supplied (u.assets path)).toFinset
  paid : C.paid = B.paid ∪ (fees (u.assets path)).toFinset

variable {T : Tree} {B : Board T} {path : Bool} {w : Window T} {u : Row}
  {X S M : ℕ}

theorem Waiting.neighbors (a : Waiting B path w) : B.neighbors w.x = {B.p w.a} := by
  rw [Board.neighbors,a.left_near,image_singleton]

theorem Waiting.next_neighbors (a : Waiting B true w) (x : ℤ) :
    (B.put w.x x).neighbors w.y = {x,B.p w.b} := by
  change (near T.R (insert w.x B.P) w.y).image (B.put w.x x).p = _
  rw [a.right_near,image_insert,image_singleton,Board.put_value,
    (Board.put_extends a.left_free x).2 (a.right rfl).1]

set_option maxHeartbeats 450000 in
theorem fill (h : B.Sound X S M) (a : Waiting B path w) (f : RowFits B path w u M) :
    ∃ C, Filled B C path w u X S M := by
  obtain ⟨eq,ok,lab,pay⟩ := f
  have pos := ok.allowed
  have unique := ok.labels
  have fresh := ok.lengths
  cases path <;>
    simp [Window.anchor,Row.assets,Asset.Allowed,Asset.labels,Asset.lengths,
      supplied,Asset.supplied,fees] at eq pos unique fresh lab pay
  · have one := eq
    have old := a.left_free
    have first := h.put old (z := u.x) (by omega) (by omega) lab
      (by rw [a.neighbors]; simpa [distance,← one] using pay)
      (by rw [a.neighbors,coe_singleton]; exact Set.injOn_singleton _ _)
    refine ⟨_,⟨Board.put_extends old u.x,first,?_,?_,?_⟩⟩
    · simp [Board.put,Window.inside]
    · simp [Board.put_labels old,supplied,Asset.supplied,Row.assets]
    · simp [Board.put_paid old,a.neighbors,fees,Row.assets,Asset.lengths,distance,one]
  · obtain ⟨left,right⟩ := eq
    have old := a.left_free
    have first := h.put old (z := u.x) (by omega) (by omega) lab.1
      (by rw [a.neighbors]; simpa [distance,← left] using pay.1)
      (by rw [a.neighbors,coe_singleton]; exact Set.injOn_singleton _ _)
    let C := B.put w.x u.x
    have no : w.y ∉ C.P := a.next_free
    have cost : C.paid = B.paid ∪ {|u.x-u.a|} := by
      simp only [C,Board.put_paid old,a.neighbors,image_singleton,distance,left]
    have near : C.neighbors w.y = {u.x,u.b} := by rw [right]; exact a.next_neighbors _
    have second := first.put no (z := u.y) (by omega) (by omega)
      (by rw [show C.labels = insert u.x B.labels from Board.put_labels old _]; simp; tauto)
      (by
        rw [near,cost]
        simp [distance,abs_sub_comm u.y u.b]
        tauto)
      (by
        rw [near]
        intro i hi j hj e
        simp at hi hj
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
          simp [distance,abs_sub_comm u.y u.b] at e ⊢ <;> tauto)
    refine ⟨_,⟨(Board.put_extends no u.y).trans (Board.put_extends old u.x),second,?_,?_,?_⟩⟩
    · change insert w.y (insert w.x B.P) = _
      ext
      simp [Window.inside,or_left_comm]
    · rw [Board.put_labels no]
      change insert u.y (B.put w.x u.x).labels = _
      rw [Board.put_labels old]
      ext
      simp [supplied,Asset.supplied,Row.assets,or_left_comm]
    · rw [Board.put_paid no,cost,near]
      ext
      simp [fees,Asset.lengths,Row.assets,distance,abs_sub_comm u.y u.b,or_left_comm]

#print axioms fill

end
end Cut.MixClose
