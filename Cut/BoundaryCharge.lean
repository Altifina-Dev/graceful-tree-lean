import Cut.BoundaryCover
import Cut.ReverseBoth

/-!
Numerical payments and their costs. The predicate on the first
coordinate will be membership in the labels of available sites.
-/

namespace Cut.Boundary
open ScaleHigh Piles List

structure Charges (eligible : ℤ → Prop) (n : ℕ) (ps : List Payment) : Prop where
  allowed : ∀ r ∈ ps, eligible r.1
  bound : ∀ z, (ps.map Prod.fst).count z ≤ n

def read (i : Bool) (r : Payment) := if i then r.2 else fee r

noncomputable def tailPay (N : ℤ) := (excess N).map (fun z => ((0 : ℤ),z))

def reversePay (P S : ℤ) (l : Reverse.Link) : Payment :=
  (l.parent (4*a0 S) (4*Q0 P S),l.label (4*a0 S) (4*Q0 P S))

variable {eligible : ℤ → Prop} {n m : ℕ} {ps qs : List Payment} {S N P : ℤ}

theorem Charges.append (p : Charges eligible n ps) (q : Charges eligible m qs) :
    Charges eligible (n+m) (ps ++ qs) := by
  refine ⟨forall_mem_append.mpr ⟨p.allowed,q.allowed⟩,?_⟩
  intro z
  rw [map_append,List.count_append]
  exact Nat.add_le_add (p.bound _) (q.bound _)

theorem tail_charge (eligible0 : eligible 0) (N : ℤ) :
    Charges eligible 3 (tailPay N) := by
  constructor
  · intro r hr
    obtain ⟨z,_,rfl⟩ := mem_map.mp hr
    exact eligible0
  · intro z
    apply count_le_length.trans
    rw [length_map,tailPay,length_map]
    exact excess_small _

theorem tail_paid (pos : 0 ≤ N) (i : Bool) :
    (tailPay N).map (read i) = excess N := by
  rw [tailPay,map_map]
  refine (map_congr_left (g := id) (fun z hz => ?_)).trans (map_id _)
  rw [excess,Finset.mem_toList,Finset.mem_Icc] at hz
  cases i
  · change fee (0,z) = z
    rw [fee_eq]
    change |z-0| = z
    rw [sub_zero,abs_of_nonneg (by omega)]
  · rfl

variable {xs ys us vs : List Slot} {ls : List Reverse.Link} {b : ℕ}

theorem reverse_charge
    (p : Reverse.Payments xs ys ls (mu S) b)
    (apart : 8*mu S < 4*Q0 P S)
    (donors : ∀ (side : Bool) d, |d| ≤ mu S →
      eligible (4*((if side then b0 P S else a0 S)+d))) :
    Charges eligible (2*b) (ls.map (reversePay P S)) := by
  constructor
  · intro r hr
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hr
    obtain ⟨d,lo,hi,eq⟩ := p.donor hl
    have e : (reversePay P S l).1 = 4*((if l.donor.high then b0 P S else a0 S)+d) := by
      simp only [reversePay,Reverse.Link.parent,Reverse.reference,eq,Q0,b0]
      split <;> omega
    rw [e]
    exact donors _ _ (abs_le.mpr ⟨lo,hi⟩)
  · intro z
    rw [map_map]
    exact p.parents _ _ apart z

theorem reverse_paid
    (p : Reverse.Payments (xs.flatMap Slot.expand) (ys.flatMap Slot.expand) ls (mu S) b)
    (bounded : ∀ w ∈ ys, 0 < w.depth ∧ w.depth < 2*Q0 P S) (i : Bool) :
    ((ls.map (reversePay P S)).map (read i)).Perm (column P S i (if i then xs else ys)) := by
  rw [map_map]
  cases i
  · have g (y : Slot) (hy : y ∈ ys.flatMap Slot.expand) :
        0 ≤ y.depth ∧ y.depth ≤ 4*Q0 P S := by
      obtain ⟨w,hw,hit⟩ := mem_flatMap.mp hy
      have := pack_range (mem_expand.mp hit).2
      have := bounded _ hw
      omega
    have eq : read false ∘ reversePay P S = Reverse.Link.pay (4*a0 S) (4*Q0 P S) := by
      funext l
      exact fee_eq _
    have same : Slot.label (4*Q0 P S) = physical P S false := by
      funext w
      simp [physical]
    rw [eq]
    have q := p.lengths (4*a0 S) (4*Q0 P S) g
    rw [same] at q
    exact q.trans (column_expand _ _ _ _)
  · exact (p.labels (4*a0 S) (4*Q0 P S)).trans (column_expand _ _ true xs)

#print axioms tail_charge
#print axioms reverse_paid
#print axioms reverse_charge

end Cut.Boundary
