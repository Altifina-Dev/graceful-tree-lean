import Cut.MixCloseIncidence

/-!
Count the remaining labels and fees by putting back the vertices
of a window temporarily, with weight zero. This also accounts for
the contribution to the parity sum at each end of the window.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B : Board T} {path : Bool} {w : Window T} {W : Finset (Window T)}
  {f : T.V → ℤ}

private theorem one (a : Waiting B path w) (none : ∀ x ∈ w.inside path, f x = 0) :
    (B.P ∪ w.inside path).card = B.P.card + arity path ∧
    (arcs T.R (B.P ∪ w.inside path)).card = (arcs T.R B.P).card + steps path ∧
    incidence T (B.P ∪ w.inside path) f = incidence T B.P f + ends path f w := by
  have x := none w.x (w.left_in path)
  cases path
  · have eq : B.P ∪ w.inside false = insert w.x B.P := by simp [Window.inside]
    rw [eq,card_insert_of_notMem a.left_free,arcs_count a.left_free,
      incidence_insert a.left_free,a.left_near]
    simp [arity,steps,ends,x]
  · have eq : B.P ∪ w.inside true = insert w.y (insert w.x B.P) := by
      ext
      simp [Window.inside,or_left_comm]
    have y := none w.y (by simp [Window.inside])
    have ne : w.x ≠ w.b := by rintro h; exact a.left_free (h ▸ (a.right rfl).1)
    rw [eq,card_insert_of_notMem a.next_free,card_insert_of_notMem a.left_free,
      arcs_count a.next_free,arcs_count a.left_free,incidence_insert a.next_free,
      incidence_insert a.left_free,a.left_near,a.right_near,card_insert_of_notMem
        (show w.x ∉ ({w.b} : Finset T.V) by simp [ne]),sum_pair ne]
    simp [arity,steps,ends,x,y,add_assoc]

theorem Pending.counts (a : Pending B path W) (full : B.P ∪ holes path W = univ)
    (none : ∀ x ∈ holes path W, f x = 0) :
    T.size = B.P.card + arity path * W.card ∧
    T.size-1 = (arcs T.R B.P).card + steps path * W.card ∧
    incidence T univ f = incidence T B.P f + ∑ w ∈ W, ends path f w := by
  induction W using Finset.induction_on generalizing B with
  | empty =>
    have eq : B.P = univ := by simpa [holes] using full
    simp [eq,arcs_size,Tree.size]
  | @insert w W hw ih =>
    have here := a.waiting w (mem_insert_self ..)
    let C : Board T := ⟨B.P ∪ w.inside path,B.p⟩
    have rem : Pending C path W := by
      have := a.shrink (C := C) (mem_insert_self w W) rfl
      rwa [erase_insert hw] at this
    rw [holes_insert,← union_assoc] at full
    rw [holes_insert] at none
    obtain ⟨v,e,i⟩ := one here (f := f) fun _ hx => none _ (mem_union_left _ hx)
    obtain ⟨u,t,j⟩ := ih rem full (fun _ hx => none _ (mem_union_right _ hx))
    simp only [C,v,e,i] at u t j
    rw [card_insert_of_notMem hw,sum_insert hw,Nat.mul_succ,Nat.mul_succ]
    omega

theorem Pending.account (a : Pending B path W) (full : B.P ∪ holes path W = univ)
    (f : T.V → ℤ) :
    mass T B.P f = incidence T B.P f + ∑ w ∈ W, ends path f w := by
  let g (x : T.V) := if x ∈ B.P then f x else 0
  have none : ∀ x ∈ holes path W, g x = 0 :=
    fun _ m => if_neg (disjoint_left.mp a.free m)
  have aux := (a.counts full none).2.2
  have eq : incidence T B.P g = incidence T B.P f := by
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨p,_,q⟩ := mem_arcs.mp hx
    simp only [g,if_pos p,if_pos q]
  rw [← mass_restrict,show (fun x => if x ∈ B.P then f x else 0) = g from rfl,aux,eq]
  congr 1
  refine sum_congr rfl ?_
  intro w hw
  have c := a.waiting w hw
  unfold ends
  split
  next p => simp [g,c.left,(c.right p).1]
  exact if_pos c.left

#print axioms Pending.counts
#print axioms Pending.account

end
end Cut.MixClose
