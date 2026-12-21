import Cut.MixCloseInsert

/-!
Earlier neighborhoods inside a pending window. Adding the first
path vertex exposes exactly two neighbors of the second, so no
outside edge needs to be reconsidered.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B C : Board T} {path : Bool} {w : Window T} {W F : Finset (Window T)}
  {X S M : ℕ}

theorem mem_holes {x : T.V} : x ∈ holes path W ↔ ∃ w ∈ W, x ∈ w.inside path := mem_biUnion

theorem holes_sub (sub : F ⊆ W) (path : Bool) : holes path F ⊆ holes path W := by
  intro x hx
  obtain ⟨w,hw,h⟩ := mem_holes.mp hx
  exact mem_holes.mpr ⟨w,sub hw,h⟩

theorem holes_insert (w : Window T) (path : Bool) (W : Finset (Window T)) :
    holes path (insert w W) = w.inside path ∪ holes path W := by
  simp [holes]

theorem Window.left_in (w : Window T) (path : Bool) : w.x ∈ w.inside path := by
  cases path <;> simp [Window.inside]

theorem Waiting.left_free (a : Waiting B path w) : w.x ∉ B.P :=
  disjoint_left.mp a.free (w.left_in path)

theorem Waiting.right_free (a : Waiting B true w) : w.y ∉ B.P :=
  disjoint_left.mp a.free (by simp [Window.inside])

theorem Waiting.left_near (a : Waiting B path w) : near T.R B.P w.x = {w.a} := by
  ext x
  rw [mem_earlier,a.first,mem_singleton]
  constructor
  · rintro ⟨hx,h|⟨rfl,rfl⟩⟩
    · exact h
    · exact (a.right_free hx).elim
  rintro rfl
  exact ⟨a.left,.inl rfl⟩

theorem Waiting.middle (a : Waiting B true w) : w.x ≠ w.y :=
  ((a.first w.y).mpr (.inr ⟨rfl,rfl⟩)).ne

theorem Waiting.next_free (a : Waiting B true w) : w.y ∉ insert w.x B.P := by
  simp [a.middle.symm,a.right_free]

theorem Waiting.right_near (a : Waiting B true w) :
    near T.R (insert w.x B.P) w.y = {w.x,w.b} := by
  ext u
  rw [mem_earlier,a.last rfl,mem_insert,mem_insert,mem_singleton]
  have := (a.right rfl).1
  constructor
  · exact And.right
  intro h
  exact ⟨h.imp_right (by rintro rfl; assumption),h⟩

theorem Waiting.anchor_eq (a : Waiting B path w) (ext : C.Extends B) :
    w.anchor C path = w.anchor B path := by
  unfold Window.anchor
  rw [ext.2 a.left]
  split
  next h => rw [ext.2 (a.right h).1]
  rfl

theorem Waiting.grow (a : Waiting B path w) (sub : B.P ⊆ C.P)
    (dis : Disjoint (w.inside path) C.P) : Waiting C path w :=
  ⟨sub a.left,fun h => ⟨sub (a.right h).1,(a.right h).2⟩,dis,a.first,a.last⟩

theorem Pending.free (a : Pending B path W) : Disjoint (holes path W) B.P := by
  refine disjoint_left.mpr ?_
  intro x hx
  obtain ⟨w,hw,m⟩ := mem_holes.mp hx
  exact disjoint_left.mp (a.waiting _ hw).free m

theorem Pending.sub (a : Pending B path W) (sub : F ⊆ W) : Pending B path F :=
  ⟨fun _ h => a.waiting _ (sub h),fun _ h _ g => a.apart (sub h) (sub g),
    fun _ h _ g => a.unique (sub h) (sub g)⟩

theorem Pending.grow (a : Pending B path W) (sub : B.P ⊆ C.P)
    (dis : Disjoint (holes path W) C.P) : Pending C path W :=
  ⟨fun w hw => (a.waiting _ hw).grow sub (Disjoint.mono_left
    (fun _ hx => mem_holes.mpr ⟨w,hw,hx⟩) dis),a.apart,a.unique⟩

theorem Pending.shrink (a : Pending B path W) (hw : w ∈ W)
    (add : C.P = B.P ∪ w.inside path) : Pending C path (W.erase w) := by
  have b := a.sub (erase_subset w W)
  apply b.grow (by rw [add]; exact subset_union_left)
  rw [add,disjoint_union_right]
  refine ⟨b.free,disjoint_left.mpr ?_⟩
  intro x hx
  obtain ⟨v,hv,m⟩ := mem_holes.mp hx
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  exact disjoint_left.mp (a.apart hv hw ne) m

theorem Pending.inj (a : Pending B path W) (h : B.Sound X S M) :
    Set.InjOn (Window.anchor B path) W := by
  intro u hu v hv e
  have eq : B.p u.a = B.p v.a := (Asset.anchor.inj e).1
  exact a.unique hu hv (h.1.labels (a.waiting _ hu).left (a.waiting _ hv).left eq)

theorem Pending.size (a : Pending B path W) (h : B.Sound X S M) :
    (anchors B path W).card = W.card := card_image_of_injOn (a.inj h)

#print axioms Pending.shrink
#print axioms Pending.size

end
end Cut.MixClose
