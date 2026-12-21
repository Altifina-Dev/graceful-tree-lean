import Cut.MixWeightScheme

/-!
Pointwise balancing, with no convergence notation. The supplied
edge list need only have the specified counts by law. Each law
has total weight one. Its actual contact, if any, can be at a
different site. There is no assumption of independence between
different edges.
-/

noncomputable section
namespace Cut.MixWeight
open Finset

def Law.isContact : Law → Bool
  | .plain => true
  | .moved _ _ _ c => c
  | _ => false

def contribution (H R : ℤ) (l : Law) (site : ℤ) (j : ℤ) :=
  recorded H R (Law.mass H l) (if l.isContact then some site else none) j

namespace Scheme

variable {I : Type*} {H R : ℤ} {ω : ℝ} {p : Scheme} {s : Finset I} {l : I → Law}

def deviation (p : Scheme) (H : ℤ) := p.T.error H p.paired p.s
def beta (p : Scheme) (H : ℤ) := (p.list.length : ℝ)/H

theorem Valid.uniform (v : p.Valid) (h : 0 < H) (eq : (s.toList.map l).Perm p.list) :
    Uniform H (fun x => ∑ i ∈ s, Law.mass H (l i) x) (p.beta H) (p.deviation H) := by
  rw [beta,p.size]
  apply Case.uniform v.ok h
  intro k _ _
  have f := (eq.map (Law.test H (cut k))).sum_eq
  rw [List.map_map] at f
  rw [prefixMass]
  simp only [sum_mul]
  rw [sum_comm]
  apply Eq.trans _ (v.ledger H k)
  apply Eq.trans _ f
  rw [Finset.sum_map_toList]
  apply sum_congr rfl
  exact fun i _ => Law.cumulative H k (l i)

theorem Valid.point (v : p.Valid) (h : 0 < H) (r : 0 ≤ R) (w : 0 ≤ ω)
    (eq : (s.toList.map l).Perm p.list) (site : I → ℤ)
    (small : ∀ i ∈ s, (l i).isContact = true →
      0 ≤ site i ∧ (site i : ℝ) ≤ ω*(R : ℝ)) :
    (∀ i ∈ s, ∑ x ∈ ranks H, Law.mass H (l i) x = 1) ∧
    (∀ i ∈ s, ∀ j, 0 ≤ contribution H R (l i) (site i) j ∧
      contribution H R (l i) (site i) j ≤ 10/(H : ℝ)) ∧
    (∀ j, (∑ i ∈ s, contribution H R (l i) (site i) j) ≤
      p.beta H + (p.beta H + 4*p.deviation H)/span R + 5*p.beta H*ω) ∧
    ∀ j, R < j → j+R < H →
      |(∑ i ∈ s, contribution H R (l i) (site i) j) - p.beta H| ≤
        2*p.deviation H/span R + 5*p.beta H*ω := by
  let q (i : I) := if (l i).isContact then some (site i) else none
  have b (i : I) (hi : i ∈ s) : Point H (Law.mass H (l i)) (5/(H : ℝ)) :=
    Law.point (v.all _ (eq.subset (List.mem_map_of_mem (mem_toList.mpr hi)))) h
  have k (i : I) (hi : i ∈ s) : Small R ω (q i) := by
    intro x e
    unfold q at e
    split at e
    · next d =>
        obtain ⟨a,c⟩ := small _ hi d
        have g := Option.some.inj e
        rw [← g]
        exact ⟨a,c.trans (mul_le_mul_of_nonneg_left (by unfold span; linarith) w)⟩
    contradiction
  have pos : 0 ≤ p.beta H := by unfold beta; positivity
  have done := smooth s (fun i => Law.mass H (l i)) q h.le r (by positivity) w pos
    (v.uniform h eq) b k
  have count : s.card = p.list.length := by simpa using eq.length_eq
  have charge : s.card*(ω*(5/(H : ℝ))) = 5*p.beta H*ω := by
    rw [count,beta]
    ring
  rw [charge,show 2*(5/(H : ℝ)) = 10/H by ring] at done
  exact ⟨fun _ _ => Law.total _ h,done⟩

#print axioms Valid.uniform
#print axioms Valid.point

end Scheme
end Cut.MixWeight
