import Cut.MixWeightEdge

/-! Exact aggregate label balance for the whole mobile forest.
Each of the four exchange supplies contributes once per vertex. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {H y : ℤ}

theorem plain_mass (m : y ∈ ranks H) : Law.mass H .plain y = 1/(H : ℝ) := by
  simp [Law.mass,Law.test,base,hit,mul_ite,m]

theorem moved_mass (m : y ∈ ranks H) (A : Trade) (i : Bool) (r : ℝ) :
    Law.mass H (.moved A i r true) y = ∑ x ∈ ranks H, A.joint H i r x y := by
  simp [Law.mass,Law.test,Trade.eval,hit,mul_ite,m]

namespace Scheme
variable (p : Scheme)

def labelRate : Option Role → ℝ
  | none => 0
  | some q => p.rate q

def labelMass (H y : ℤ) (q : Option Role) := Law.mass H (p.tested q true) y

theorem label_diff (v : p.Valid) (h : 0 < H) (m : y ∈ ranks H) (q : Option Role) :
    |p.labelMass H y q - 1/(H : ℝ)| ≤ 8*p.labelRate q/H := by
  cases q with
  | none => simp [labelMass,tested,labelRate,plain_mass m]
  | some q =>
    simp only [labelMass,tested,moved_mass m]
    exact (p.deal q.1).trade.label_error _ h (p.permitted v q).1 m

theorem labels_sum (m : y ∈ ranks H) (o : ℕ) :
    ((p.roles o).map (p.labelMass H y)).sum = p.labels H o y := by
  simp only [roles,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate,nsmul_eq_mul,labelMass,tested,if_true,plain_mass m,moved_mass m,
    labels,Deal.labels,deal,rate,amount,count,Bool.false_eq_true,if_false]
  ring

end Scheme

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)
variable [Fintype V] {ω : ℝ} {s : Finset (Edge V)} {o : ℕ}

theorem aggregate (a : L.Regular d ω s o) (m : y ∈ ranks d.H) :
    ∑ x, d.p.labelMass d.H y (L.role x) = Fintype.card V/(d.H : ℝ) := by
  have count : Fintype.card V = d.p.vertices o := by
    simpa only [List.length_map,length_toList,card_univ,Scheme.roles_length] using
      a.vertices.length_eq
  have eq := (a.vertices.map (d.p.labelMass d.H y)).sum_eq
  rw [List.map_map,sum_map_toList,Scheme.labels_sum _ m] at eq
  rw [count]
  exact eq.trans (d.val.balanced o m)

variable [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem place_labels (a : L.Regular d ω s o) (j : ℤ) :
    ∑ x, (L.place d).avg (fun z => hit j (z x)) ≤ Fintype.card V/(d.H : ℝ) := by
  let m (x : V) := Law.mass d.H (d.p.tested (L.role x) true)
  have pos : 0 ≤ Fintype.card V/(d.H : ℝ) := by
    have := d.h
    positivity
  have b : Point d.H (fun y => ∑ x, m x y) (Fintype.card V/(d.H : ℝ)) := by
    intro y hy
    exact (show 0 ≤ _ ∧ _ ≤ _ from
      ⟨pos.trans_eq (L.aggregate d a hy).symm,(L.aggregate d a hy).le⟩)
  simp only [L.place_label d]
  rw [← shifted_sum d.H d.R j univ m]
  exact (b.shifted_bounds pos d.r j).2

#print axioms place_labels
end Layout

end Cut.MixWeight
