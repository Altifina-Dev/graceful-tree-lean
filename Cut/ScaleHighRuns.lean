import Cut.ScaleHighSlots

/-!
The half-scale assigned to a supplier side has s consecutive
deficits. Scan them backwards to number the suppliers, so the
outer depth of the leaf increases strictly in the forward scan.
-/

namespace Cut.ScaleHigh

variable {S s t i j k : ℤ} {b : Bool} {l r : Leaf}

/-- Exclusive upper bound on this side's part of the scale. -/
def top (s : ℤ) (b : Bool) : ℤ := if b then 4*s else 3*s

def index (s : ℤ) (b : Bool) (j : ℤ) : ℤ := (top s b-1-j)*(s/radix)/s

def issue (s : ℤ) (b : Bool) (j : ℤ) : Slot :=
  if cutoff ≤ s then offer s b (index s b j) else if b then one else zero

theorem issue_high (s : ℤ) (b : Bool) (j : ℤ) : (issue s b j).high = b := by
  unfold issue
  split
  · rfl
  · cases b <;> rfl

theorem index_bounds (big : cutoff ≤ s) (lo : top s b-s ≤ j) (hi : j < top s b) :
    0 ≤ index s b j ∧ index s b j < s/radix := by
  have pos : 0 < s := by unfold cutoff radix at big; omega
  have n : 0 < s/radix := by unfold cutoff radix at big; unfold radix; omega
  unfold index
  rw [Int.le_ediv_iff_mul_le pos,Int.ediv_lt_iff_lt_mul pos,zero_mul,mul_comm (s/radix) s]
  exact ⟨mul_nonneg (by omega) n.le,mul_lt_mul_of_pos_right (by omega) n⟩

theorem index_mono (big : cutoff ≤ s) (le : j ≤ k) :
    index s b k ≤ index s b j := by
  have pos : 0 < s := by unfold cutoff radix at big; omega
  have n : 0 < s/radix := by unfold cutoff radix at big; unfold radix; omega
  apply (Int.le_ediv_iff_mul_le pos).mpr
  exact ((Int.le_ediv_iff_mul_le pos).mp (le_refl (index s b k))).trans
    (mul_le_mul_of_nonneg_right (by omega) n.le)

/-- Equal indices occupy fewer than twice the nominal group size
in distance, since the supplier count is rounded down. -/
theorem index_close (big : cutoff ≤ s) (eq : index s b j = index s b k) :
    k-j < 2*radix := by
  have pos : 0 < s := by unfold cutoff radix at big; omega
  have n : 0 < s/radix := by unfold cutoff radix at big; unfold radix; omega
  have size : s ≤ 2*radix*(s/radix) := by unfold radix at *; omega
  have low : index s b j * s ≤ (top s b-1-k)*(s/radix) :=
    (Int.le_ediv_iff_mul_le pos).mp eq.le
  have high : (top s b-1-j)*(s/radix) < index s b j * s+s :=
    (Int.ediv_le_iff_le_mul pos).mp (le_refl _)
  apply lt_of_mul_lt_mul_right _ n.le
  rw [sub_mul]
  have sub : (top s b-1-j)*(s/radix)-(top s b-1-k)*(s/radix) =
      k*(s/radix)-j*(s/radix) := by simp only [sub_mul]; omega
  omega

theorem issue_mono (s : ℤ) (b : Bool) (le : j ≤ k) :
    (issue s b k).depth ≤ (issue s b j).depth := by
  unfold issue
  split
  · next big =>
      have := index_mono (b := b) big le
      cases b <;> simp [offer] <;> omega
  · exact le_refl _

/-- A payment at an ordinary dyadic scale. The terminal scale may
stop after the first entry assigned to a high supplier. -/
structure Run (S s : ℤ) (l : Leaf) : Prop where
  scale : Scale S s
  lower : top s l.slot.high-s ≤ l.deficit
  upper : l.deficit < top s l.slot.high
  supplier : l.slot = issue s l.slot.high l.deficit

def Initial (l : Leaf) : Prop := l.deficit < 2*first ∧ l.slot = zero

def Valid (S : ℤ) (l : Leaf) : Prop :=
  l.deficit ∈ due S ∧ (Initial l ∨ ∃ s, Run S s l)

theorem realize (a : Large S) (h : j ∈ due S) :
    ∃ l : Leaf, Valid S l ∧ l.deficit = j := by
  by_cases init : j < 2*first
  · exact ⟨⟨zero,j⟩,⟨h,.inl ⟨init,rfl⟩⟩,rfl⟩
  obtain ⟨s,sc,lo,hi⟩ := a.scale (le_of_not_gt init) (mem_due.mp h).2.1
  let b := decide (3*s ≤ j)
  let r : Leaf := ⟨issue s b j,j⟩
  have side : r.slot.high = b := issue_high _ _ _
  refine ⟨r,⟨h,.inr ⟨s,sc,?_,?_,?_⟩⟩,rfl⟩
  · rw [side]
    change top s b-s ≤ j
    simp only [top,b,decide_eq_true_eq]
    split <;> omega
  · rw [side]
    change j < top s b
    simp only [top,b,decide_eq_true_eq]
    split <;> omega
  · rw [side]

namespace Run

theorem stages (h : Run S s l) : 2*s ≤ l.deficit ∧ l.deficit < 4*s := by
  have := h.scale.pos
  have lo := h.lower
  have hi := h.upper
  unfold top at lo hi
  split at lo <;> split at hi <;> omega

theorem win (h : Run S s l) (big : cutoff ≤ s) : Window s l.slot := by
  obtain ⟨lo,hi⟩ := index_bounds big h.lower h.upper
  have eq := h.supplier
  rw [issue,if_pos big] at eq
  exact eq.symm ▸ offer_window l.slot.high big lo hi

theorem early (h : Run S s l) (small : s < cutoff) :
    l.slot = if l.slot.high then one else zero := by
  have eq := h.supplier
  rwa [issue,if_neg (not_le.mpr small)] at eq

theorem use (h : Run S s l) : l.slot = zero ∨ Offered S l.slot := by
  rcases le_or_gt cutoff s with big|small
  · obtain ⟨lo,hi⟩ := index_bounds big h.lower h.upper
    have eq := h.supplier
    rw [issue,if_pos big] at eq
    exact .inr (.inr ⟨_,_,h.scale,big,lo,hi,eq⟩)
  · have eq := h.early small
    split at eq
    · exact .inr (.inl eq)
    · exact .inl eq

theorem strict (h : Run S s l) (g : Run S s r) (same : l.slot.high = r.slot.high)
    (lt : l.deficit < r.deficit) : l.input.depth < r.input.depth := by
  have e := h.supplier
  rw [same] at e
  have mono := issue_mono s r.slot.high lt.le
  rw [← e,← g.supplier] at mono
  change l.deficit-l.slot.depth < r.deficit-r.slot.depth
  omega

theorem equal_index (h : Run S s l) (g : Run S s r) (big : cutoff ≤ s)
    (same : l.slot = r.slot) : index s l.slot.high l.deficit = index s l.slot.high r.deficit := by
  have e := h.supplier
  have f := g.supplier
  rw [← same] at f
  rw [issue,if_pos big] at e f
  have q := congrArg Slot.depth (e.symm.trans f)
  cases side : l.slot.high <;> simp [offer,side] at q <;> omega

end Run

theorem Valid.use (h : Valid S l) : l.slot = zero ∨ Offered S l.slot := by
  rcases h.2 with a|⟨_,b⟩
  · exact .inl a.2
  · exact b.use

#print axioms realize
#print axioms index_close

end Cut.ScaleHigh
