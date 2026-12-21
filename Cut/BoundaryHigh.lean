import Cut.BoundaryBatch

/-!
Numerical columns of the surviving high-output payments. Recover
the slot from its physical label before using the supplier bound.
-/

namespace Cut.Boundary
open ScaleHigh Piles List

def highParent (P : ℤ) (l : Leaf) := l.slot.label (2*P)
def highInput (P : ℤ) (l : Leaf) := l.input.label (2*P)
def highPay (P : ℤ) (rs : List Leaf) :=
  rs.flatMap (fun l => batch (highParent P l) (highInput P l))

def highSlots (S : ℤ) (rs : List Leaf) (i : Bool) :=
  if i then rs.map (takeInput S) else rs.map (takeOutput S)

variable {eligible : ℤ → Prop} {S P : ℤ} {ss : List Slot} {rows rs : List Leaf} {l : Leaf}

theorem high_small (p : Plan S ss rows) (room : 3*T S ≤ 2*P) (hl : l ∈ rows) :
    2*l.slot.depth < 2*P := by
  have := p.large.big
  rcases p.supplier _ hl with e|e
  · rw [e]
    change 2*(0:ℤ) < 2*P
    unfold T at room
    omega
  · have := (p.clean _ e).small
    unfold T at *
    omega

theorem high_paid (p : Plan S ss rows) (room : 3*T S ≤ 2*P) (sub : rs <+ rows)
    (i : Bool) :
    ((highPay P rs).map (read i)).Perm (column P S i (highSlots S rs i)) := by
  have even (l : Leaf) (hl : l ∈ rs) : highParent P l % 2 = 0 := by
    have := p.even (sub.subset hl)
    unfold highParent Slot.label
    split <;> omega
  refine (paid_batches (highParent P) (highInput P) even i).trans (Perm.of_eq ?_)
  unfold column highSlots
  cases i
  · simp only [Bool.false_eq_true,↓reduceIte,map_map]
    congr 1
    apply map_congr_left
    intro l hl
    have due := (mem_due.mp (p.valid _ (sub.subset hl)).1).2.1
    change l.pay (2*P) = 0 + (long S l.deficit).label (2*Q0 P S)
    rw [Leaf.payment (due.trans room),long_label,zero_add]
  · simp only [↓reduceIte,map_map]
    congr 1
    exact map_congr_left (fun l _ => (relative_label S P l.input).symm)

theorem high_charge (p : Plan S ss rows) (room : 3*T S ≤ 2*P) (sub : rs <+ rows)
    (eligible0 : eligible 0) (slots : ∀ w ∈ ss, eligible (2*w.label (2*P))) :
    Charges eligible (3*allowance.toNat) (highPay P rs) := by
  refine charges_batches (highParent P) (highInput P) ?_ ?_
  · intro l hl
    rcases p.supplier _ (sub.subset hl) with eq|hit
    · unfold highParent
      rw [eq]
      exact eligible0
    · exact slots _ hit
  · intro l hl
    have eq (r : Leaf) (hr : r ∈ rs) :
        (2*highParent P r == 2*highParent P l) = (r.slot == l.slot) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,highParent]
      refine ⟨fun e => ?_,fun e => by rw [e]⟩
      exact Slot.label_inj (high_small p room (sub.subset hr)) (high_small p room (sub.subset hl))
        (by omega)
    rw [filter_congr (fun r hr => eq _ hr)]
    have le : charge rs l.slot ≤ charge rows l.slot := (sub.filter _).length_le
    have bound := p.cost l.slot
    change charge rs l.slot ≤ allowance.toNat
    omega

#print axioms high_paid
#print axioms high_charge

end Cut.Boundary
