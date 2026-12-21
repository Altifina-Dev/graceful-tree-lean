import Cut.ReverseScale
import Cut.ScaleHighUnits

/-!
A link in original units gives one leaf, at a parent of offset 4d
from the chosen reference. The two references are a and a+Q.
-/

namespace Cut.Reverse

open ScaleHigh List

def reference (a Q : ℤ) (w : Slot) := (if w.high then a+Q else a) + w.depth

def Link.label (a Q : ℤ) (l : Link) := a + l.input.label Q

def Link.parent (a Q : ℤ) (l : Link) := reference a Q l.donor

def Link.pay (a Q : ℤ) (l : Link) := |l.label a Q - l.parent a Q|

theorem Link.pays (a Q : ℤ) (l : Link) (lo : 0 ≤ l.output.depth) (hi : l.output.depth ≤ Q) :
    l.pay a Q = l.output.label Q := by
  cases i : l.input.high <;> cases j : l.output.high <;>
    simp [pay,label,parent,donor,reference,Slot.label,i,j,abs_eq_max_neg] <;> omega

/-- All offsets are physical multiples of four, including those
used for nonmultiples of four on the leaf and length lists. -/
structure Payments (xs ys : List Slot) (rs : List Link) (μ : ℤ) (r : ℕ) : Prop
    extends Matching xs ys rs (4*μ) r where
  grid : ∀ l ∈ rs, l.donor.depth % 4 = 0

variable {xs ys : List Slot} {rs : List Link} {μ : ℤ} {r : ℕ}

theorem Payments.donor (p : Payments xs ys rs μ r) {l : Link} (hl : l ∈ rs) :
    ∃ d : ℤ, -μ ≤ d ∧ d ≤ μ ∧ l.donor.depth = 4*d := by
  have := p.range _ hl
  have := p.grid _ hl
  exact ⟨l.donor.depth/4,by omega,by omega,by omega⟩

theorem Payments.labels (p : Payments xs ys rs μ r) (a Q : ℤ) :
    (rs.map (Link.label a Q)).Perm (xs.map (fun x => a + x.label Q)) := by
  simpa only [map_map,Function.comp_def,Link.label] using
    p.inputs.map (fun x => a + x.label Q)

theorem Payments.lengths (p : Payments xs ys rs μ r) (a Q : ℤ)
    (bounds : ∀ y ∈ ys, 0 ≤ y.depth ∧ y.depth ≤ Q) :
    (rs.map (Link.pay a Q)).Perm (ys.map (Slot.label Q)) := by
  apply Perm.trans _ (p.outputs.map _)
  rw [map_map]
  apply Perm.of_eq
  exact map_congr_left (fun l hl => l.pays a Q (bounds _ (p.output hl)).1
    (bounds _ (p.output hl)).2)

theorem Payments.parents (p : Payments xs ys rs μ r) (a Q : ℤ) (apart : 8*μ < Q)
    (z : ℤ) : (rs.map (Link.parent a Q)).count z ≤ 2*r := by
  by_cases hit : z ∈ rs.map (Link.parent a Q)
  · obtain ⟨t,ht,rfl⟩ := mem_map.mp hit
    have eq (l : Link) (hl : l ∈ rs) :
        (l.parent a Q == t.parent a Q) = (l.donor == t.donor) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,Link.parent]
      refine ⟨fun e => ?_,fun h => by rw [h]⟩
      have u := p.range _ hl
      have v := p.range _ ht
      generalize l.donor = i at *
      generalize t.donor = j at *
      obtain ⟨b,x⟩ := i
      obtain ⟨c,y⟩ := j
      cases b <;> cases c <;> simp [reference] at e u v ⊢ <;> omega
    have count : (rs.map (Link.parent a Q)).count (t.parent a Q) = cost rs t.donor := by
      rw [cost,count_eq_countP,count_eq_countP,countP_map,countP_map]
      exact countP_congr (fun l hl => Bool.eq_iff_iff.mp (eq l hl))
    exact count.trans_le (p.cost_le _)
  rw [count_eq_zero_of_not_mem hit]
  exact Nat.zero_le _

#print axioms Payments.parents
#print axioms Payments.lengths

end Cut.Reverse
