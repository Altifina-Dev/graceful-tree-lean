import Cut.MixWeightTotals

/-! Uniform point bounds for individual vertices and edges.
For a mobile edge folding double counts zero, giving a valid
upper estimate even there. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def atomAt {A : Type*} (q : Pick.Law A) (f : A → ℤ) (j : ℤ) :=
  q.avg (fun z => hit j (f z))

theorem atomAt_nonneg {A : Type*} (q : Pick.Law A) (f : A → ℤ) (j : ℤ) :
    0 ≤ atomAt q f j := q.avg_nonneg (fun _ _ => by unfold hit; split <;> norm_num)

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def labelAt (x : V) := atomAt (L.place d) (fun z => z x)
def edgeAt (e : Edge V) := atomAt (L.place d) (fun z => e.read z)

theorem label_individual (x : V) (j : ℤ) :
    L.labelAt d x j ≤ (1+8*d.p.labelRate (L.role x))/d.H := by
  let q := L.role x
  have r : 0 ≤ d.p.labelRate q := by
    cases q with
    | none => exact le_rfl
    | some u => exact (d.p.permitted d.val u).1
  have h := d.h
  have b : Point d.H (Law.mass d.H (d.p.tested q true))
      ((1+8*d.p.labelRate q)/d.H) := by
    intro y hy
    have v : (d.p.tested q true).Good := by
      cases q with
      | none => trivial
      | some u => exact d.p.permitted d.val u
    refine ⟨Law.nonneg v h y,?_⟩
    rw [add_div,add_comm]
    exact sub_le_iff_le_add.mp (abs_le.mp (d.p.label_diff d.val h hy q)).2
  rw [labelAt,atomAt,L.place_label d]
  exact (b.shifted_bounds (by positivity) d.r j).2

theorem mobile_upper {x y : V} (m : L.Admissible (.mobile x y)) (j : ℤ) :
    L.edgeAt d (.mobile x y) j ≤
      folded d.H d.R (Law.mass d.H (L.law d.p (.mobile x y))) j := by
  have b (z : V → ℤ) (hz : z ∈ (L.raw d).supp) : |z y-z x| ∈ ranks d.H := by
    have a := L.raw_rank d hz x
    have c := L.raw_rank d hz y
    simp only [mem_ranks,abs_eq_max_neg] at a c ⊢
    omega
  simp only [edgeAt,atomAt,Edge.read,place,shiftedRaw,Pick.Law.avg_bind,Pick.Law.avg_map,
    L.two_steps d _ _ m.1 m.2.1 (hit j),Pick.Law.avg_const]
  have sg (z : V → ℤ) := abs_sign d.R (z y-z x) j
  simp only [sg]
  have pt (u : ℤ) : hit j |u| ≤ hit j u + hit (-j) u := by
    simp only [hit,abs_eq_max_neg]
    split_ifs <;> first | omega | norm_num
  have eq (k : ℤ) :
      (L.raw d).avg (fun z => noise d.R (fun t => hit k (|z y-z x|+t))) =
        shifted d.H d.R (Law.mass d.H (L.law d.p (.mobile x y))) k := by
    rw [avg_noise (L.raw d) d.r (fun z t => hit k (|z y-z x|+t)),signed_shift]
    exact congrArg (noise d.R) (funext fun t =>
      expand_rank (L.raw d) (z := fun z => |z y-z x|) b (L.raw_mobile d m)
        (fun u => hit k (u+t)))
  rw [folded,← eq,← eq,← Pick.Law.avg_add]
  apply Pick.Law.avg_mono
  intro z _
  simp only [noise,← offset_avg d.r,← Pick.Law.avg_add]
  exact Pick.Law.avg_mono _ fun _ _ => Pick.Law.avg_mono _ fun _ _ => pt _

theorem upper_all {e : Edge V} (m : L.Admissible e) (j : ℤ) :
    L.edgeAt d e j ≤ contribution d.H d.R (L.law d.p e) e.site j := by
  cases e with
  | mobile x y =>
    simp only [contribution,L.isContact,Bool.false_eq_true,if_false]
    exact L.mobile_upper d m j
  | contact x a =>
    simp only [edgeAt,atomAt,Edge.read,Edge.site,contribution,law,tag,Tag.law,
      Scheme.tested_contact,if_true]
    rw [L.place_one d x (fun y => hit j (y-a)),signed_contact]

#print axioms label_individual
#print axioms upper_all
end Layout

end Cut.MixWeight
