import Cut.MixWeightProduct

/-! Rank, offset, and exchange laws for an individual mobile vertex.
The old rank is uniform even at a vertex of reversed parity. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def uniform {H : ℤ} (h : 0 < H) : Pick.Law ℤ where
  supp := ranks H
  mass _ := 1/(H : ℝ)
  nonneg _ _ := by positivity
  norm := by
    rw [sum_const,nsmul_eq_mul,rank_card h.le]
    have : 0 < (H : ℝ) := by exact_mod_cast h
    field_simp

def offset {R : ℤ} (r : 0 ≤ R) : Pick.Law ℤ :=
  uniform (show 0 < R+1 by omega)

theorem offset_avg {R : ℤ} (r : 0 ≤ R) (f : ℤ → ℝ) :
    (offset r).avg f = mean R f := by
  simp only [offset,uniform,Pick.Law.avg,Int.cast_add,Int.cast_one,← mul_sum,
    mean,span,offsets]
  ring

def turn (H : ℤ) (i : Bool) (x : ℤ) := if i then H-1-x else x

theorem turn_avg {H : ℤ} (h : 0 < H) (i : Bool) (f : ℤ → ℝ) :
    (uniform h).avg (fun x => f (turn H i x)) = base H f := by
  cases i
  · rfl
  change (∑ x ∈ ranks H, 1/(H : ℝ)*f (H-1-x)) = _
  apply sum_bij' (fun x _ => H-1-x) (fun x _ => H-1-x)
  · intro x hx
    rw [mem_ranks] at hx ⊢
    omega
  · intro x hx
    rw [mem_ranks] at hx ⊢
    omega
  · exact fun _ _ => by omega
  · exact fun _ _ => by omega
  · exact fun _ _ => rfl

abbrev Role := Bool × Bool

namespace Scheme
variable (p : Scheme)

def deal (b : Bool) := if b then p.T.II else p.T.I
def amount (b : Bool) := if b then p.T.massII p.s else p.T.massI p.s
def count (q : Role) :=
  if q.1 then (if q.2 then p.v else p.u) else (if q.2 then p.t else p.n)
def rate (q : Role) := intensity (p.amount q.1) (p.count q)

theorem permitted (v : p.Valid) (q : Role) :
    0 ≤ p.rate q ∧ 8*p.rate q ≤ 1 := by
  rcases q with ⟨_|_,_|_⟩
  · exact v.first.small
  · exact v.second.small
  · exact v.third.small
  · exact v.fourth.small

def tested (q : Option Role) (c : Bool) : Law :=
  match q with
  | none => if c then .plain else .paired
  | some z => .moved (p.deal z.1).trade z.2 (p.rate z) c

theorem tested_contact (q : Option Role) (c : Bool) : (p.tested q c).isContact = c := by
  cases q <;> cases c <;> rfl

end Scheme

structure Draw where
  H : ℤ
  R : ℤ
  p : Scheme
  h : 0 < H
  r : 0 ≤ R
  val : p.Valid

namespace Draw
variable (d : Draw)

def kernel (q : Role) (x : ℤ) (hx : x ∈ ranks d.H) : Pick.Law ℤ :=
  let ht := d.p.permitted d.val q
  let A := (d.p.deal q.1).trade
  let ok := A.stochastic d.h q.2 ht.1 ht.2 hx
  { supp := ranks d.H
    mass := A.kernel d.H q.2 (d.p.rate q) x
    nonneg := fun y _ => ok.1 y
    norm := ok.2.1 }

def split (q : Option Role) (x : ℤ) : Pick.Law ℤ := match q with
  | none => .point x
  | some z => if m : x ∈ ranks d.H then d.kernel z x m else .point x

theorem split_avg (q : Option Role) (c : Bool) (f : ℤ → ℝ) :
    base d.H (fun x => (d.split q x).avg (fun y =>
      f (if c then y else |d.H-1-x-y|))) = (d.p.tested q c).test d.H f := by
  cases q with
  | none => cases c <;> simp [split,Scheme.tested,Law.test]
  | some q =>
    apply sum_congr rfl
    intro x hx
    dsimp only [split]
    rw [dif_pos hx,Pick.Law.avg,mul_sum]
    apply sum_congr rfl
    intro y _
    have ht := d.p.permitted d.val q
    rw [← mul_assoc]
    exact congrArg (· * _) (((d.p.deal q.1).trade.stochastic d.h q.2 ht.1 ht.2 hx).2.2 y)

#print axioms split_avg
end Draw

end Cut.MixWeight
