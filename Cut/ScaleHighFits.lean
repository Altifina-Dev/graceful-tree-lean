import Cut.ScaleHighSelect
import Cut.ScaleHighCancel

/-!
The windows used in closing the prescribed set and the old path
occupy no provisional leaf label. Write all of them as outer slots,
so this comparison also works for the physical representatives.
-/

namespace Cut.ScaleHigh
open List

def reference (S : ℤ) (b : Bool) (i : ℤ) : Slot :=
  ⟨b,2*(a0 S + if b then -i else i)⟩

structure Parameter (S d : ℤ) : Prop where
  residue : d%12 = 1
  lo : S ≤ 1000*d
  hi : 1000000*d ≤ 1000*S+mu S

def Outer (S : ℤ) (w : Slot) : Prop :=
  w ∈ path ∨ Offered S w ∨ Band S w.depth ∨ (w.high = true ∧ Closure S w.depth)

variable {S P i j d : ℤ} {s w : Slot} {ss : List Slot} {rs rows : List Leaf}

theorem reference_label (P S : ℤ) (b : Bool) (i : ℤ) :
    (reference S b i).label (2*P) = 2*((if b then b0 P S else a0 S)+i) := by
  cases b <;> simp [reference,Slot.label,b0]
  omega

theorem reference_inj {b c : Bool} :
    reference S b i = reference S c j ↔ b = c ∧ i = j := by
  cases b <;> cases c <;> simp [reference]

theorem reference_even (S i : ℤ) (b : Bool) : (reference S b i).depth%2 = 0 := by
  simp [reference]

theorem Large.donor (a : Large S) (b : Bool) (le : |i| ≤ mu S) :
    Band S (reference S b i).depth := by
  have := a.base
  have := a.big
  rw [abs_le] at le
  unfold mu radix at le
  cases b <;> simp only [Band,reference,Bool.false_eq_true,↓reduceIte] <;> omega

theorem Parameter.band (h : Parameter S d) (a : Large S) (b : Bool) (le : |i| ≤ 2*d) :
    Band S (reference S b i).depth := by
  have := a.base
  have := a.big
  have hi := h.hi
  rw [abs_le] at le
  unfold mu radix at hi
  cases b <;> simp only [Band,reference,Bool.false_eq_true,↓reduceIte] <;> omega

theorem Parameter.far (h : Parameter S d) (a : Large S) (b : Bool) (small : |j| ≤ mu S)
    (big : d ≤ |i|) :
    2*S < 100000*|(reference S b i).depth-(reference S b j).depth| := by
  have := a.big
  have := h.lo
  rw [abs_le] at small
  rw [abs_eq_max_neg] at big
  unfold mu radix at small
  cases b <;> simp only [reference,Bool.false_eq_true,↓reduceIte,abs_eq_max_neg] <;> omega

theorem SlotOK.low_residue (ok : SlotOK S w) (b : w.high = false) :
    (w.depth/2)%12 = 3 := by
  have := ok.residue b
  omega

theorem SlotOK.misses (ok : SlotOK S w) (band : Band S i) :
    w.depth ≠ i := by
  have := ok.separated
  have := ok.positive
  unfold Band at band
  omega

theorem SlotOK.small (ok : SlotOK S w) : 1000*w.depth ≤ 310*T S := by
  have := ok.positive
  cases b : w.high
  · exact ok.low b
  · have := ok.high b
    omega

theorem Outer.fit (h : Outer S w) (a : Large S) :
    0 ≤ w.depth ∧ 100*w.depth < 284*T S ∧ w.depth < 2*R S := by
  have := a.big
  have := a.boundary
  have bound : 0 ≤ w.depth ∧ 100*w.depth < 284*T S := by
    rcases h with p | s | b | ⟨_,c⟩
    · simp only [path,zero,mem_cons,not_mem_nil,or_false] at p
      rcases p with rfl|rfl|rfl <;> simp [T] <;> omega
    · have := (s.ok a).positive
      have := (s.ok a).small
      omega
    · unfold Band at b
      unfold T
      omega
    · unfold Closure T at c
      unfold T
      omega
  unfold T at *
  omega

theorem InputOK.boundary (h : InputOK S w) (a : Large S) :
    0 < w.depth ∧ 100*w.depth < 284*T S ∧ w.depth < 2*R S := by
  have := h.positive
  have := h.upper
  have := a.boundary
  have := a.big
  unfold T at *
  omega

theorem Plan.outer_free (p : Plan S ss rows) {l : Leaf} (hl : l ∈ rows) :
    ¬ Outer S l.input := by
  have b := p.bounds l hl
  rintro (e|s|e|⟨c,e⟩)
  · exact b.clear e
  · exact p.free l hl ((p.positions _).mpr s)
  · exact b.donor e
  · exact b.closure c e

theorem Plan.physical_fit (p : Plan S ss rows) (sub : rs <+ rows) {l : Leaf}
    (hl : l ∈ rs.flatMap Leaf.expand) :
    0 < l.input.depth ∧ l.input.depth < 4*R S := by
  have b := (p.actual_free sub hl).1.boundary p.large
  have : 2*l.input.back.depth-1 ≤ l.input.depth ∧ l.input.depth ≤ 2*l.input.back.depth+1 :=
    pack_range (mem_pack.mpr rfl)
  omega

theorem Plan.physical_free (p : Plan S ss rows) (sub : rs <+ rows) {l : Leaf}
    (hl : l ∈ rs.flatMap Leaf.expand) (outer : Outer S w) (room : 12*T S ≤ P) :
    l.input.label P ≠ w.twice.label P := by
  have := (p.actual_range sub hl).2.1
  have := outer.fit p.large
  have := p.large.big
  have small : 2*w.twice.depth < P := by
    change 2*(2*w.depth) < P
    unfold T at *
    omega
  intro eq
  have hit := mem_map_of_mem (f := Leaf.input) hl
  rw [p.actual_inputs sub,mem_expanded,Slot.label_inj (by omega) small eq,Slot.back_twice] at hit
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hit
  exact p.outer_free (sub.subset hr) outer

#print axioms Parameter.band
#print axioms Plan.physical_free
#print axioms Plan.physical_fit

end Cut.ScaleHigh
