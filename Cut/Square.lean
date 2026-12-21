import Cut.Cyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Square paths and their interlacing in Section 7. A path is indexed by
its birth stage t. Along it, the three consecutive vertices X(z), Y(z),
X(z+1) have the same t and successive integer coordinates on the two lists.
The two arms traverse the rows of the square in opposite directions.
-/

namespace Cut.Cyclic

open Set

abbrev Slot := ℤ × ℤ

/-- X slots of the square. For each t the coordinate z runs from
t+1−l to l−t inclusive. -/
def xs (l : ℤ) := {p : Slot | p.1 ∈ first l ∧ p.1+1-l ≤ p.2 ∧ p.2 ≤ l-p.1}

/-- Each gap between successive X slots contains one Y. -/
def ys (l : ℤ) := {p : Slot | p.1 ∈ first l ∧ p.1+1-l ≤ p.2 ∧ p.2 < l-p.1}

/-- The two ends of each path, both on X. -/
def ends (l : ℤ) := {p : Slot | p.1 ∈ first l ∧ (p.2 = p.1+1-l ∨ p.2 = l-p.1)}

def xRow (p : Slot) := if p.2 ≤ 0 then p.1-p.2 else p.1+p.2-1

def xIndex (p : Slot) := if p.2 ≤ 0 then -p.2 else 2*p.1+p.2

def yRow (p : Slot) := if p.2 < 0 then p.1-p.2 else p.1+p.2

def yIndex (p : Slot) := if p.2 < 0 then -p.2-1 else 2*p.1+p.2

def xRank (p : Slot) := xRow p * xRow p + xRow p + xIndex p

def yRank (p : Slot) := yRow p * yRow p + shift (yRow p) (yIndex p)

theorem xRow_mem (l : ℤ) : MapsTo xRow (xs l) (first l) := by
  rintro ⟨t,z⟩ ⟨⟨ht,ht'⟩,hz,hz'⟩
  simp only [first, mem_interval, xRow] at *
  omega

theorem yRow_mem (l : ℤ) : MapsTo yRow (ys l) (first l) := by
  rintro ⟨t,z⟩ ⟨⟨ht,ht'⟩,hz,hz'⟩
  simp only [first, mem_interval, yRow] at *
  omega

/-- X row r contains 2r+2 slots, including the first X of path r. -/
theorem xIndex_bij {r l : ℤ} (hr : r ∈ first l) :
    BijOn xIndex {p | p ∈ xs l ∧ xRow p = r} (first (2*r+2)) := by
  simp only [first, mem_interval] at hr
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨t,z⟩ ⟨hp,he⟩
    simp only [xs, mem_setOf_eq, xRow, xIndex, first, mem_interval] at *
    omega
  · rintro ⟨t,z⟩ ⟨hp,he⟩ ⟨t',z'⟩ ⟨hp',he'⟩ hi
    simp only [xs, mem_setOf_eq, xRow, xIndex, first, mem_interval, Prod.mk.injEq] at *
    omega
  · intro j hj
    simp only [first, mem_interval] at hj
    by_cases h : j ≤ r
    · refine ⟨(r-j,-j), ?_, ?_⟩ <;>
        simp only [xs, mem_setOf_eq, xRow, xIndex, first, mem_interval] <;> omega
    · refine ⟨(j-r-1,2*r+2-j), ?_, ?_⟩ <;>
        simp only [xs, mem_setOf_eq, xRow, xIndex, first, mem_interval] <;> omega

/-- Y row r is indexed by the 2r old ends and one new path. -/
theorem yIndex_bij {r l : ℤ} (hr : r ∈ first l) :
    BijOn yIndex {p | p ∈ ys l ∧ yRow p = r} (first (2*r+1)) := by
  simp only [first, mem_interval] at hr
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨t,z⟩ ⟨hp,he⟩
    simp only [ys, mem_setOf_eq, yRow, yIndex, first, mem_interval] at *
    omega
  · rintro ⟨t,z⟩ ⟨hp,he⟩ ⟨t',z'⟩ ⟨hp',he'⟩ hi
    simp only [ys, mem_setOf_eq, yRow, yIndex, first, mem_interval, Prod.mk.injEq] at *
    omega
  · intro j hj
    simp only [first, mem_interval] at hj
    by_cases h : j < r
    · refine ⟨(r-j-1,-j-1), ?_, ?_⟩ <;>
        simp only [ys, mem_setOf_eq, yRow, yIndex, first, mem_interval] <;> omega
    · refine ⟨(j-r,2*r-j), ?_, ?_⟩ <;>
        simp only [ys, mem_setOf_eq, yRow, yIndex, first, mem_interval] <;> omega

theorem xRow_bij {r l : ℤ} (hr : r ∈ first l) :
    BijOn xRank {p | p ∈ xs l ∧ xRow p = r}
      (interval (r*r+r) ((r+1)*(r+1)+(r+1))) := by
  have h := translate (xIndex_bij hr) (r*r+r)
  rw [add_zero, show r*r+r+(2*r+2) = (r+1)*(r+1)+(r+1) by ring] at h
  apply h.congr
  rintro p ⟨_,he⟩
  simp only [xRank, he]

theorem yRow_bij {r l : ℤ} (hr : r ∈ first l) :
    BijOn yRank {p | p ∈ ys l ∧ yRow p = r}
      (interval (r*r) ((r+1)*(r+1))) := by
  have h := translate ((shift_bij r).comp (yIndex_bij hr)) (r*r)
  rw [add_zero, show r*r+(2*r+1) = (r+1)*(r+1) by ring] at h
  apply h.congr
  rintro p ⟨_,he⟩
  simp only [yRank, he, Function.comp_apply]

theorem xRank_bij {l : ℤ} (hl : 0 ≤ l) :
    BijOn xRank (xs l) (first (l*l+l)) := by
  have h := layers (fun r => r*r+r) xRow hl
    (fun i j hi hij => by dsimp only; nlinarith) (xRow_mem l) (fun _ hr => xRow_bij hr)
  simpa only [zero_mul, add_zero] using h

theorem yRank_bij {l : ℤ} (hl : 0 ≤ l) :
    BijOn yRank (ys l) (first (l*l)) := by
  have h := layers (fun r => r*r) yRow hl
    (fun i j hi hij => by dsimp only; nlinarith) (yRow_mem l) (fun _ hr => yRow_bij hr)
  simpa only [zero_mul] using h

theorem ends_bij {l : ℤ} (hl : 0 < l) :
    BijOn xRank (ends l) (interval (l*l-l) (l*l+l)) := by
  have he : ends l = {p | p ∈ xs l ∧ xRow p = l-1} := by
    ext ⟨t,z⟩
    simp only [ends, xs, first, mem_interval, mem_setOf_eq, xRow]
    omega
  rw [he, show l*l-l = (l-1)*(l-1)+(l-1) by ring]
  simpa only [sub_add_cancel] using xRow_bij (show l-1 ∈ first l from ⟨by omega, by omega⟩)

/-- An edge of the path is specified by its Y slot and a choice of
previous (false) or next (true) X slot. -/
abbrev EdgeSlot := Slot × Bool

def edges (l : ℤ) := ys l ×ˢ (univ : Set Bool)

def neighbor (e : EdgeSlot) : Slot := (e.1.1, if e.2 then e.1.2 + 1 else e.1.2)

theorem neighbor_maps (l : ℤ) : MapsTo neighbor (edges l) (xs l) := by
  rintro ⟨⟨t,z⟩,b⟩ ⟨hy,_⟩
  simp only [ys, xs, first, mem_interval, mem_setOf_eq, neighbor] at *
  omega

def edgeRank (e : EdgeSlot) := xRank (neighbor e) + yRank e.1

/-- On the arm z<0 we read the matched pair of X blocks backwards. -/
def flipArm (p : Slot) (b : Bool) := if p.2 < 0 then !b else b

theorem flipArm_twice (p : Slot) (b : Bool) : flipArm p (flipArm p b) = b := by
  unfold flipArm
  split <;> simp

def pairSlot (e : EdgeSlot) : ℤ × Bool := (yIndex e.1, flipArm e.1 e.2)

theorem pairSlot_bij {r l : ℤ} (hr : r ∈ first l) :
    BijOn pairSlot {e | e ∈ edges l ∧ yRow e.1 = r} (first (2*r+1) ×ˢ univ) := by
  have h := yIndex_bij hr
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨p,b⟩ ⟨⟨hp,_⟩,he⟩
    exact ⟨h.mapsTo ⟨hp,he⟩, trivial⟩
  · rintro ⟨p,b⟩ ⟨⟨hp,_⟩,he⟩ ⟨q,c⟩ ⟨⟨hq,_⟩,he'⟩ eq
    simp only [pairSlot, Prod.mk.injEq] at eq
    have e : p = q := h.injOn ⟨hp,he⟩ ⟨hq,he'⟩ eq.1
    subst q
    exact Prod.ext rfl (by simpa only [flipArm_twice] using congrArg (flipArm p) eq.2)
  · rintro ⟨i,b⟩ ⟨hi,_⟩
    obtain ⟨p, ⟨hp,he⟩,eq⟩ := h.surjOn hi
    exact ⟨(p,flipArm p b), ⟨⟨hp,trivial⟩,he⟩, Prod.ext eq (flipArm_twice p b)⟩

/-- The X blocks at row r start at r²−r and r²+r+1. -/
theorem neighbor_rank (e : EdgeSlot) :
    let r := yRow e.1
    xRank (neighbor e) = r*r-r + yIndex e.1 + if flipArm e.1 e.2 then 2*r+1 else 0 := by
  rcases e with ⟨⟨t,z⟩,b⟩
  rcases lt_trichotomy z 0 with h|h|h
  · have hz : z ≤ 0 := by omega
    have hz' : z+1 ≤ 0 := by omega
    cases b <;> simp [xRank, xRow, xIndex, neighbor, yRow, yIndex, flipArm, h, hz, hz'] <;> ring
  · subst z
    cases b <;> simp [xRank, xRow, xIndex, neighbor, yRow, yIndex, flipArm] <;> ring
  · have hz : ¬z ≤ 0 := by omega
    have hz' : ¬z+1 ≤ 0 := by omega
    have hn : ¬z < 0 := by omega
    cases b <;> simp [xRank, xRow, xIndex, neighbor, yRow, yIndex, flipArm, hn, hz, hz'] <;> ring

theorem edgeRank_eq (e : EdgeSlot) :
    edgeRank e = 2*yRow e.1*yRow e.1 + passRank (yRow e.1) (pairSlot e) := by
  unfold edgeRank
  rw [neighbor_rank]
  simp only [passRank, pairSlot, yRank]
  ring

theorem edgeRow_bij {r l : ℤ} (hr : r ∈ first l) :
    BijOn edgeRank {e | e ∈ edges l ∧ yRow e.1 = r}
      (interval (2*r*r) (2*(r+1)*(r+1))) := by
  have h := translate ((pass_bij r).comp (pairSlot_bij hr)) (2*r*r)
  rw [add_zero, show 2*r*r+2*(2*r+1) = 2*(r+1)*(r+1) by ring] at h
  apply h.congr
  rintro e ⟨_,he⟩
  simp only [edgeRank_eq, he, Function.comp_apply]

theorem edgeRank_bij {l : ℤ} (hl : 0 ≤ l) :
    BijOn edgeRank (edges l) (first (2*l*l)) := by
  have h := layers (fun r => 2*r*r) (fun e : EdgeSlot => yRow e.1) hl
    (fun i j hi hij => by dsimp only; nlinarith)
    (show MapsTo (fun e : EdgeSlot => yRow e.1) (edges l) (first l) from
      fun _ he => yRow_mem l he.1) (fun _ hr => edgeRow_bij hr)
  simpa only [mul_zero] using h

/-- Interlaced X and Y ranks, and actual edge payments. -/
def interX (d : ℤ) (p : ℤ × Slot) := (2*d+1)*xRank p.2 + p.1

def interY (d : ℤ) (p : ℤ × Slot) := (2*d+1)*yRank p.2 + residue d p.1

def interEdge (d : ℤ) (p : ℤ × EdgeSlot) :=
  interX d (p.1,neighbor p.2) + interY d (p.1,p.2.1)

/-- The integer a*t+x enumerates the paths of all copies. -/
theorem path_count {a l : ℤ} (ha : 0 ≤ a) (hl : 0 ≤ l) :
    BijOn (fun p : ℤ × ℤ => a*p.2+p.1) (first a ×ˢ first l) (first (a*l)) := by
  have g : BijOn (fun x : ℤ => x) (first a) (interval 0 (0+a)) := by
    rw [zero_add]
    exact bijOn_id _
  simpa only [mul_zero, add_zero] using interlace ha hl (bijOn_id (s := first l)) g

/-- All four consecutive rank lists, for any odd number of copies.
The endpoint interval consists of exactly the last 2q positions of X. -/
theorem squares {d l : ℤ} (hd : 0 ≤ d) (hl : 0 < l) :
    let a := 2*d+1
    let q := a*l
    let b := a*l*l
    BijOn (interX d) (first a ×ˢ xs l) (first (b+q)) ∧
    BijOn (interY d) (first a ×ˢ ys l) (first b) ∧
    BijOn (interEdge d) (first a ×ˢ edges l) (interval d (d+2*b)) ∧
    BijOn (interX d) (first a ×ˢ ends l) (interval (b-q) (b+q)) := by
  intro a q b
  have ha : 0 ≤ a := by unfold a; omega
  have hx : BijOn (fun x : ℤ => x) (first a) (interval 0 (0+a)) := by
    rw [zero_add]
    exact bijOn_id _
  have hy : BijOn (residue d) (first a) (interval 0 (0+a)) := by
    rw [zero_add]
    exact residue_bij d
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := interlace ha (by nlinarith : 0 ≤ l*l+l) (xRank_bij hl.le) hx
    rw [mul_zero, add_zero, add_zero, show a*(l*l+l) = b+q by unfold b q; ring] at h
    exact h
  · have h := interlace ha (by nlinarith : 0 ≤ l*l) (yRank_bij hl.le) hy
    rw [mul_zero, add_zero, add_zero, show a*(l*l) = b by unfold b; ring] at h
    exact h
  · have h := interlace ha (by nlinarith : 0 ≤ 2*l*l) (edgeRank_bij hl.le) (residue_sums d)
    rw [mul_zero, zero_add, show a*(2*l*l)+d = d+2*b by unfold b; ring] at h
    apply h.congr
    intro p _
    dsimp only [interEdge, interX, interY, edgeRank, a]
    ring
  · have h := interlace ha (by omega : l*l-l ≤ l*l+l) (ends_bij hl) hx
    rw [add_zero, add_zero, show a*(l*l-l) = b-q by unfold b q; ring,
      show a*(l*l+l) = b+q by unfold b q; ring] at h
    exact h

/-- Steps of every path, now numbered consecutively from zero. -/
abbrev Visit := ℤ × ℤ × ℤ

def length (l t : ℤ) := 4*(l-t)-2

def visits (d l : ℤ) := {p : Visit | p.1 ∈ first (2*d+1) ∧ p.2.1 ∈ first l ∧
  0 ≤ p.2.2 ∧ p.2.2 ≤ length l p.2.1}

def steps (d l : ℤ) := {p : Visit | p.1 ∈ first (2*d+1) ∧ p.2.1 ∈ first l ∧
  0 ≤ p.2.2 ∧ p.2.2 < length l p.2.1}

def marks (d l : ℤ) := {p : Visit | p.1 ∈ first (2*d+1) ∧ p.2.1 ∈ first l ∧
  (p.2.2 = 0 ∨ p.2.2 = length l p.2.1)}

def nextVisit (p : Visit) : Visit := (p.1,p.2.1,p.2.2+1)

def slotAt (l : ℤ) (p : Visit) : ℤ × Slot := (p.1,p.2.1,p.2.1+1-l+p.2.2/2)

def edgeAt (l : ℤ) (p : Visit) : ℤ × EdgeSlot :=
  (p.1,(slotAt l p).2,decide (p.2.2 % 2 = 1))

/-- The first coordinate is false on X and true on Y. -/
def walk (d l : ℤ) (p : Visit) : Bool × ℤ :=
  if p.2.2 % 2 = 0 then (false,interX d (slotAt l p)) else (true,interY d (slotAt l p))

def payment (d l : ℤ) (p : Visit) := (walk d l p).2 + (walk d l (nextVisit p)).2

theorem length_bounds {t l : ℤ} (ht : t ∈ first l) :
    2 ≤ length l t ∧ length l t ≤ 4*l-2 ∧ length l t % 2 = 0 := by
  simp only [length, first, mem_interval] at *
  omega

theorem step_visits {d l : ℤ} {p : Visit} (hp : p ∈ steps d l) :
    p ∈ visits d l ∧ nextVisit p ∈ visits d l := by
  simp only [nextVisit, visits, steps, mem_setOf_eq, first, mem_interval] at *
  omega

theorem walk_crosses (d l : ℤ) (p : Visit) :
    (walk d l p).1 ≠ (walk d l (nextVisit p)).1 := by
  by_cases h : p.2.2 % 2 = 0
  · have h' : (p.2.2+1) % 2 ≠ 0 := by omega
    simp [walk, nextVisit, h, h']
  · have h' : (p.2.2+1) % 2 = 0 := by omega
    simp [walk, nextVisit, h, h']

theorem payment_eq (d l : ℤ) (p : Visit) :
    payment d l p = interEdge d (edgeAt l p) := by
  rcases p with ⟨x,t,j⟩
  by_cases h : j % 2 = 0
  · have h' : (j+1) % 2 ≠ 0 := by omega
    simp [payment, walk, nextVisit, edgeAt, interEdge, neighbor, slotAt, h, h',
      show (j+1)/2 = j/2 by omega]
  · have h' : (j+1) % 2 = 0 := by omega
    have h'' : j % 2 = 1 := by omega
    simp [payment, walk, nextVisit, edgeAt, interEdge, neighbor, slotAt, h', h'',
      show (j+1)/2 = j/2+1 by omega, add_assoc]
    exact add_comm _ _

theorem edgeAt_bij (d l : ℤ) :
    BijOn (edgeAt l) (steps d l) (first (2*d+1) ×ˢ edges l) := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨x,t,j⟩ ⟨hx,ht,hj,hj'⟩
    dsimp only at hj
    exact ⟨hx, ⟨ht, by dsimp [slotAt, edgeAt]; omega, by
      dsimp [slotAt, edgeAt]; unfold length at hj'; dsimp only at *; omega⟩, trivial⟩
  · rintro ⟨x,t,j⟩ _ ⟨y,u,k⟩ _ he
    simp only [edgeAt, slotAt, Prod.mk.injEq, decide_eq_decide] at he
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨x,⟨t,z⟩,b⟩ ⟨hx,⟨ht,hz,hz'⟩,_⟩
    dsimp only at hx ht hz hz'
    cases b
    · refine ⟨(x,t,2*(z-t-1+l)), ⟨hx, ht, ?_, ?_⟩, ?_⟩ <;>
        simp [edgeAt, slotAt, length] <;> omega
    · refine ⟨(x,t,2*(z-t-1+l)+1), ⟨hx, ht, ?_, ?_⟩, ?_⟩ <;>
        simp [edgeAt, slotAt, length] <;> omega

theorem payment_bij {d l : ℤ} (hd : 0 ≤ d) (hl : 0 < l) :
    BijOn (payment d l) (steps d l) (interval d (d+2*((2*d+1)*l*l))) := by
  have h := (squares hd hl).2.2.1.comp (edgeAt_bij d l)
  exact h.congr (fun p _ => (payment_eq d l p).symm)

theorem even_slots (d l : ℤ) :
    BijOn (slotAt l) {p | p ∈ visits d l ∧ p.2.2 % 2 = 0} (first (2*d+1) ×ˢ xs l) := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨x,t,j⟩ ⟨⟨hx,ht,hj,hj'⟩,_⟩
    dsimp only [length] at hj hj'
    exact ⟨hx, ht, by dsimp [slotAt]; omega, by dsimp [slotAt]; omega⟩
  · rintro ⟨x,t,j⟩ ⟨_,hj⟩ ⟨y,u,k⟩ ⟨_,hk⟩ he
    simp only [slotAt, Prod.mk.injEq] at *
    omega
  · rintro ⟨x,t,z⟩ ⟨hx,ht,hz,hz'⟩
    dsimp only at hz hz'
    refine ⟨(x,t,2*(z-t-1+l)), ⟨⟨hx,ht,?_,?_⟩,?_⟩,?_⟩ <;>
      simp [length, slotAt] <;> omega

theorem odd_slots (d l : ℤ) :
    BijOn (slotAt l) {p | p ∈ visits d l ∧ p.2.2 % 2 ≠ 0} (first (2*d+1) ×ˢ ys l) := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨x,t,j⟩ ⟨⟨hx,ht,hj,hj'⟩,ho⟩
    dsimp only [length] at hj hj' ho
    exact ⟨hx, ht, by dsimp [slotAt]; omega, by dsimp [slotAt]; omega⟩
  · rintro ⟨x,t,j⟩ ⟨_,hj⟩ ⟨y,u,k⟩ ⟨_,hk⟩ he
    simp only [slotAt, Prod.mk.injEq] at *
    omega
  · rintro ⟨x,t,z⟩ ⟨hx,ht,hz,hz'⟩
    dsimp only at hz hz'
    refine ⟨(x,t,2*(z-t-1+l)+1), ⟨⟨hx,ht,?_,?_⟩,?_⟩,?_⟩ <;>
      simp [length, slotAt] <;> omega

theorem mark_visits {d l : ℤ} {p : Visit} (hp : p ∈ marks d l) :
    p ∈ visits d l ∧ p.2.2 % 2 = 0 := by
  simp only [marks, visits, length, first, mem_interval, mem_setOf_eq] at *
  omega

theorem mark_slots (d l : ℤ) :
    BijOn (slotAt l) (marks d l) (first (2*d+1) ×ˢ ends l) := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨x,t,j⟩ ⟨hx,ht,hj⟩
    dsimp only [length] at hj
    exact ⟨hx, ht, by dsimp [slotAt]; omega⟩
  · intro p hp q hq he
    exact (even_slots d l).injOn (mark_visits hp) (mark_visits hq) he
  · rintro ⟨x,t,z⟩ ⟨hx,ht,hz⟩
    dsimp only at hz
    refine ⟨(x,t,2*(z-t-1+l)), ⟨hx,ht,?_⟩,?_⟩ <;> simp [length, slotAt]
    omega

def lists (u v : ℤ) := {p : Bool × ℤ | if p.1 then p.2 ∈ first v else p.2 ∈ first u}

/-- Every list position occurs exactly once across all paths. In particular
each walk is simple and distinct walks are vertex-disjoint. -/
theorem walk_bij {d l : ℤ} (hd : 0 ≤ d) (hl : 0 < l) :
    let a := 2*d+1
    let b := a*l*l
    BijOn (walk d l) (visits d l) (lists (b+a*l) b) := by
  intro a b
  have hx := (squares hd hl).1.comp (even_slots d l)
  have hy := (squares hd hl).2.1.comp (odd_slots d l)
  refine BijOn.mk ?_ ?_ ?_
  · intro p hp
    unfold walk
    split
    · exact hx.mapsTo ⟨hp,by assumption⟩
    · exact hy.mapsTo ⟨hp,by assumption⟩
  · intro p hp q hq he
    unfold walk at he
    split_ifs at he with h k k
    · exact hx.injOn ⟨hp,h⟩ ⟨hq,k⟩ (congrArg Prod.snd he)
    · simp at he
    · simp at he
    · exact hy.injOn ⟨hp,h⟩ ⟨hq,k⟩ (congrArg Prod.snd he)
  · rintro ⟨side,i⟩ hi
    cases side
    · obtain ⟨p,⟨hp,h⟩,he⟩ := hx.surjOn (show i ∈ first (b+a*l) from hi)
      exact ⟨p,hp,by rw [walk,if_pos h]; exact Prod.ext rfl he⟩
    · obtain ⟨p,⟨hp,h⟩,he⟩ := hy.surjOn (show i ∈ first b from hi)
      exact ⟨p,hp,by rw [walk,if_neg h]; exact Prod.ext rfl he⟩

theorem walk_ends {d l : ℤ} (hd : 0 ≤ d) (hl : 0 < l) :
    let a := 2*d+1
    let b := a*l*l
    (∀ p ∈ marks d l, (walk d l p).1 = false) ∧
    BijOn (fun p => (walk d l p).2) (marks d l) (interval (b-a*l) (b+a*l)) := by
  intro a b
  constructor
  · intro p hp
    rw [walk, if_pos (mark_visits hp).2]
  · apply ((squares hd hl).2.2.2.comp (mark_slots d l)).congr
    intro p hp
    dsimp only
    rw [walk, if_pos (mark_visits hp).2]
    rfl

/-- The path construction, with each walk indexed by its copy and birth row. -/
theorem square_cover {d l : ℤ} (hd : 0 ≤ d) (hl : 0 < l) :
    let a := 2*d+1
    let q := a*l
    let b := a*l*l
    BijOn (fun p : ℤ × ℤ => a*p.2+p.1) (first a ×ˢ first l) (first q) ∧
    (∀ t ∈ first l, 2 ≤ length l t ∧ length l t ≤ 4*l-2 ∧ length l t % 2 = 0) ∧
    BijOn (walk d l) (visits d l) (lists (b+q) b) ∧
    (∀ p ∈ steps d l, p ∈ visits d l ∧ nextVisit p ∈ visits d l ∧
      (walk d l p).1 ≠ (walk d l (nextVisit p)).1) ∧
    BijOn (payment d l) (steps d l) (interval d (d+2*b)) ∧
    (∀ p ∈ marks d l, (walk d l p).1 = false) ∧
    BijOn (fun p => (walk d l p).2) (marks d l) (interval (b-q) (b+q)) := by
  exact ⟨path_count (by omega) hl.le, fun _ ht => length_bounds ht,
    walk_bij hd hl, fun p hp => ⟨(step_visits hp).1, (step_visits hp).2, walk_crosses d l p⟩,
    payment_bij hd hl, walk_ends hd hl⟩

/-- Twice the rank sum in a translated block. -/
theorem rank_total (n : ℕ) (u v : ℤ) :
    2 * (∑ i ∈ Finset.range n, (u + v*(i : ℤ))) =
      (n : ℤ) * (2*u + v*(n-1 : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-- Width at b in the initial square. The only omissions below 2b are
the d smallest sums, assigned to exceptional edges. -/
def startWidth (b d : ℕ) : ℤ :=
  4 * (∑ i ∈ Finset.range b, ((b : ℤ) + (-1)*(i : ℤ))) -
    (∑ i ∈ Finset.range (2*b), (2*(b : ℤ) + (-1)*(i : ℤ))) +
    (∑ i ∈ Finset.range d, (2*(b : ℤ) + (-1)*(i : ℤ)))

theorem square_width (d l : ℕ) :
    let a := 2*d+1
    let b := a*l*l
    let q := a*l
    2 * startWidth b d = 2*(q : ℤ)*q - d*(d-1 : ℤ) := by
  intro a b q
  unfold startWidth
  have h := rank_total b b (-1)
  have h' := rank_total (2*b) (2*(b : ℤ)) (-1)
  have h'' := rank_total d (2*(b : ℤ)) (-1)
  have hq : (q : ℤ)*q = (2*(d : ℤ)+1)*b := by
    unfold q b a
    push_cast
    ring
  push_cast at h'
  rw [mul_assoc 2 (q : ℤ), hq]
  linarith only [h,h',h'']

/-- The exact endpoint and payment identity at the first boundary.
The marked ranks start at b−q and the free sums start at d. -/
theorem square_moment (d l : ℕ) :
    let a := 2*d+1
    let b := a*l*l
    let q := a*l
    2 * (∑ i ∈ Finset.range (b+q), (i : ℤ)) +
    2 * (∑ i ∈ Finset.range b, (i : ℤ)) -
      (∑ i ∈ Finset.range (2*q), ((b : ℤ)-q+i)) =
      (∑ i ∈ Finset.range (2*b), ((d : ℤ)+i)) := by
  intro a b q
  have hx := rank_total (b+q) 0 1
  have hy := rank_total b 0 1
  have hm := rank_total (2*q) ((b : ℤ)-q) 1
  have hz := rank_total (2*b) d 1
  simp only [one_mul, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hx hy hm hz
  have hq : (q : ℤ)*q = (2*(d : ℤ)+1)*b := by
    unfold q b a
    push_cast
    ring
  linarith only [hx,hy,hm,hz,hq]

#print axioms square_moment
#print axioms square_cover
#print axioms square_width
#print axioms walk_bij
#print axioms walk_ends
#print axioms walk_crosses
#print axioms payment_bij
#print axioms path_count
#print axioms squares
#print axioms edgeRank_bij
#print axioms xRank_bij
#print axioms yRank_bij
#print axioms ends_bij

end Cut.Cyclic
