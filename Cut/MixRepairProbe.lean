import Cut.MixRepairDense
import Cut.MixRepairRoom

/-!
One family of integer tests suffices for all requests to designated
rows. In particular an arbitrary new path anchor need not itself
occur in the dictionary.
-/

namespace Cut.MixRepair
open Rotation Finset
open scoped Classical
noncomputable section

inductive Probe
  | ordinary (z : Port)
  | anchor (a b : ℤ)
  | pair (e : Edge) (v : ℤ)
  | odd (e : Edge)
  deriving DecidableEq, Repr

def anchorRow (M a b s : ℤ) : Row :=
  ⟨a,400*M/1000+s,600*M/1000+3*s,b⟩

def internal (M : ℤ) (u : Row) :=
  [atX M u.x,atY M u.y,Signed M first (u.x-u.a),Signed M middle (u.y-u.x),
    Signed M last (u.b-u.y)]

def pairValue (M s : ℤ) := M/50+s
def oddValue (M s : ℤ) := 2*(M/100+s)+(1-gap M%2)

def possibleEnds (M : ℤ) := (Icc 0 M).filter (fun a => 45*M ≤ 100*a ∧ 100*a ≤ 55*M)
def pieces (M : ℤ) := (Icc (-M) M).filter (fun v => v ≠ 0 ∧ 100*|v| ≤ M)

def probes (path : Bool) (M : ℤ) :=
  (tags path M).image Probe.ordinary ∪
  (if path then ((possibleEnds M) ×ˢ (possibleEnds M)).image (Function.uncurry Probe.anchor)
    else ∅) ∪
  ((lengths path).toFinset ×ˢ pieces M).image (Function.uncurry Probe.pair) ∪
  (if path then (lengths path).toFinset.image Probe.odd else ∅)

def tests (path : Bool) (M K : ℤ) : Probe → Finset ℤ
  | .ordinary z => seeds path M K z
  | .anchor a b => (Icc 1 (K/1000)).filter (fun s => Apart true (anchorRow M a b s))
  | _ => Icc 1 (K/1000)

def ask (path : Bool) (M : ℤ) : Probe → ℤ → Finset Port
  | .ordinary z,s => requests path M z s
  | .anchor a b,s => (internal M (anchorRow M a b s)).toFinset
  | .pair e v,s => {Signed M e (pairValue M s), Signed M e (v-pairValue M s)}
  | .odd e,s => {Signed M e (oddValue M s)}

def Permitted (path : Bool) (M : ℤ) : Probe → Prop
  | .ordinary z => z ∈ tags path M
  | .anchor a b => path = true ∧ (Asset.anchor a b).Allowed true M
  | .pair e v => e ∈ lengths path ∧ v ≠ 0 ∧ 100*|v| ≤ M
  | .odd e => path = true ∧ e ∈ lengths path

variable {path : Bool} {M K s : ℤ} {p : Probe}

theorem mem_probes : p ∈ probes path M ↔ Permitted path M p := by
  cases p <;> cases path <;>
    simp [probes,Permitted,Function.uncurry,possibleEnds,pieces,
      Asset.Allowed,abs_eq_max_neg] <;> omega

theorem lengths_size (path : Bool) : (lengths path).toFinset.card ≤ 3 :=
  (List.toFinset_card_le _).trans (by cases path <;> decide)

theorem probes_size (path : Bool) (h : 1 ≤ M) :
    (probes path M).card ≤ 100*M.toNat^2 := by
  have a := (card_image_le (s := tags path M) (f := Probe.ordinary)).trans (tags_count path h)
  have b : (possibleEnds M).card ≤ 2*M.toNat := by
    refine le_trans (card_filter_le _ _) ?_
    rw [Int.card_Icc]
    omega
  have c : (pieces M).card ≤ 3*M.toNat := by
    refine le_trans (card_filter_le _ _) ?_
    rw [Int.card_Icc]
    omega
  have d := lengths_size path
  have u : (if path then ((possibleEnds M) ×ˢ (possibleEnds M)).image
      (Function.uncurry Probe.anchor) else ∅).card ≤ (2*M.toNat)*(2*M.toNat) := by
    split
    · exact card_image_le.trans ((card_product _ _).trans_le (Nat.mul_le_mul b b))
    · simp
  have v := (card_image_le (s := (lengths path).toFinset ×ˢ pieces M)
    (f := Function.uncurry Probe.pair)).trans ((card_product _ _).trans_le (Nat.mul_le_mul d c))
  have w : (if path then (lengths path).toFinset.image Probe.odd else ∅).card ≤ 3 := by
    split
    · exact card_image_le.trans d
    · simp
  have aux {α : Type} [DecidableEq α] {s t : Finset α} {i j : ℕ}
      (hs : s.card ≤ i) (ht : t.card ≤ j) : (s ∪ t).card ≤ i+j :=
    (card_union_le _ _).trans (Nat.add_le_add hs ht)
  refine (aux (aux (aux a u) v) w).trans ?_
  have one : 1 ≤ M.toNat := by omega
  have le := Nat.mul_le_mul_left M.toNat one
  nlinarith only [one,le]

#print axioms mem_probes
#print axioms probes_size

end
end Cut.MixRepair
