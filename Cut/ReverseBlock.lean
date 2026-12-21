import Cut.ScaleHighBase
import Mathlib.Data.List.Sort

/-!
Match a block of inputs to a block of outputs in reverse order.
On either side of the input list, no two arrows can ask for
the same signed offset. Ties on the output list are harmless.
-/

namespace Cut.Reverse

open ScaleHigh List

structure Link where
  input : Slot
  output : Slot
  deriving DecidableEq, Repr

/-- The donor uses the high reference exactly when the arrow switches
sides. Its offset is expressed in the depth units of the two lists. -/
def Link.donor (l : Link) : Slot :=
  ⟨l.input.high ^^ l.output.high,
   if l.input.high then l.output.depth - l.input.depth else l.input.depth - l.output.depth⟩

def sideCost (rs : List Link) (w : Slot) (s : Bool) :=
  (rs.filter (fun l => l.input.high == s && l.donor == w)).length

def cost (rs : List Link) (w : Slot) := (rs.map Link.donor).count w

theorem cost_split (rs : List Link) (w : Slot) :
    cost rs w = sideCost rs w false + sideCost rs w true := by
  induction rs with
  | nil => simp [cost,sideCost]
  | cons l rs ih =>
    unfold cost sideCost at *
    cases h : l.input.high <;> by_cases hw : l.donor = w <;>
      simp [h,hw] at * <;> omega

def Ascending (xs : List Slot) := xs.Pairwise (fun i j => i.depth ≤ j.depth)

def Ordered (rs : List Link) :=
  rs.Pairwise (fun i j => i.input ≠ j.input ∧
    i.input.depth ≤ j.input.depth ∧ j.output.depth ≤ i.output.depth)

variable {rs : List Link} {xs ys : List Slot}

theorem order_exists (xs : List Slot) : ∃ zs, zs.Perm xs ∧ Ascending zs := by
  let le (x y : Slot) := decide (x.depth ≤ y.depth)
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Int.le_trans
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Int.le_total _ _
  refine ⟨_,mergeSort_perm xs le,?_⟩
  simpa only [Ascending,le,decide_eq_true_eq] using sorted_mergeSort tr total xs

theorem Ordered.bound (o : Ordered rs) (w : Slot) (s : Bool) : sideCost rs w s ≤ 1 := by
  let keep (l : Link) := l.input.high == s && l.donor == w
  have no : (rs.filter keep).Pairwise (fun _ _ => False) := by
    apply (o.filter keep).imp_of_mem
    intro i j hi hj h
    obtain ⟨ne,up,down⟩ := h
    have read (l : Link) (hl : l ∈ rs.filter keep) :
        l.input.high = s ∧ l.donor.depth = w.depth := by
      have m : l.input.high = s ∧ l.donor = w := by simpa [keep] using (mem_filter.mp hl).2
      exact ⟨m.1,congrArg Slot.depth m.2⟩
    obtain ⟨si,di⟩ := read i hi
    obtain ⟨sj,dj⟩ := read j hj
    have eq : i.input.depth = j.input.depth := by
      cases s <;> simp only [Link.donor,si,sj,Bool.false_eq_true,if_false,if_true] at di dj <;>
        omega
    apply ne
    exact (show ∀ x y : Slot, x.high = y.high → x.depth = y.depth → x = y from
      by rintro ⟨u,i⟩ ⟨v,j⟩; simp; exact And.intro) _ _ (si.trans sj.symm) eq
  change (rs.filter keep).length ≤ 1
  generalize rs.filter keep = ls at *
  rcases ls with _ | ⟨u,_ | ⟨v,l⟩⟩
  · decide
  · exact le_rfl
  exact ((pairwise_cons.mp no).1 _ mem_cons_self).elim

theorem block (nx : xs.Nodup) (sx : Ascending xs) (sy : Ascending ys)
    (len : xs.length = ys.length) :
    ∃ rs : List Link, rs.map Link.input = xs ∧ rs.map Link.output = ys.reverse ∧ Ordered rs := by
  let rs := (xs.zip ys.reverse).map (fun ij => Link.mk ij.1 ij.2)
  have first : rs.map Link.input = xs := by
    unfold rs
    rw [map_map]
    exact map_fst_zip (by simp [len])
  have last : rs.map Link.output = ys.reverse := by
    unfold rs
    rw [map_map]
    exact map_snd_zip (by simp [len])
  have nd : (rs.map Link.input).Nodup := first.symm ▸ nx
  have up : Ascending (rs.map Link.input) := first.symm ▸ sx
  have down : (rs.map Link.output).Pairwise (fun x y => y.depth ≤ x.depth) := by
    rw [last,pairwise_reverse]
    exact sy
  exact ⟨rs,first,last,pairwise_and_iff.mpr ⟨pairwise_map.mp nd,
    pairwise_and_iff.mpr ⟨(pairwise_map (f := Link.input)).mp up,
      (pairwise_map (f := Link.output)).mp down⟩⟩⟩

#print axioms Ordered.bound
#print axioms block

end Cut.Reverse
