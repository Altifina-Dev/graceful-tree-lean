import Cut.MixWeightCodeRange
import Cut.MixWeightPin

/-! Any two prescribed numbers using different sets of numerical
indices cost two factors. The estimate includes a singleton inside
a difference and two differences sharing one index. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable {d : Draw} {D : Reserve path}
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def codes (F : Proposal V W path → Prop) :=
  ((U.proposals K).supp.filter F).image Proposal.read

theorem code_bound (P : Pattern V W path) (nz : P.Good)
    {B : ℝ} (h : 3/2*(1/(d.H : ℝ)) ≤ B)
    (a : ∀ x, 3/(Fintype.card W : ℝ)*D.mark x ≤ B)
    (r : 1/span d.R ≤ B)
    (F : Proposal V W path → Prop) (ok : ∀ z, F z → P.active z) :
    MixMenu.prob (U.proposals K) F ≤
      (Codes.records (U.codes K F) P.dom).card * B^P.size := by
  let s := Codes.records (U.codes K F) P.dom
  have bound (z : Proposal V W path) (hz : z ∈ (U.proposals K).supp) :
      MixMenu.hit (F z) ≤ ∑ u ∈ s, (P.set u).test z := by
    by_cases b : F z
    · have m : Codes.project P.dom z.read ∈ s := by
        simp only [s,Codes.records,codes,mem_image,mem_filter]
        exact ⟨z.read,⟨z,⟨hz,b⟩,rfl⟩,rfl⟩
      have eq := P.realizes z (Codes.project P.dom z.read) (ok z b)
        (fun i hi => (if_pos hi).symm)
      rw [MixMenu.hit_true b,← eq]
      exact single_le_sum (f := fun u => (P.set u).test z)
        (fun _ _ => Pattern.nonneg _ _) m
    rw [MixMenu.hit_false b]
    exact sum_nonneg fun _ _ => Pattern.nonneg _ _
  apply ((U.proposals K).avg_mono bound).trans
  rw [Pick.Law.avg_sum]
  have k (u : Index V W path → ℤ) (_ : u ∈ s) :
      (U.proposals K).avg (P.set u).test ≤ B^P.size := by
    simpa only [P.set_size] using U.joint_bound K _ (P.set_good nz u) h a r
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum k

theorem pair_bound (P : Pattern V W path) (nz : P.Good)
    {B : ℝ} (h : 3/2*(1/(d.H : ℝ)) ≤ B)
    (a : ∀ x, 3/(Fintype.card W : ℝ)*D.mark x ≤ B)
    (r : 1/span d.R ≤ B)
    (p q : Pin (Index V W path)) (ip : p.scope ⊆ P.dom) (iq : q.scope ⊆ P.dom)
    (ne : p.scope ≠ q.scope) :
    MixMenu.prob (U.proposals K) (fun z => P.active z ∧ p.Holds z.read ∧ q.Holds z.read) ≤
      4*(d.range.card : ℝ)^(P.size-2)*B^P.size := by
  let F (z : Proposal V W path) := P.active z ∧ p.Holds z.read ∧ q.Holds z.read
  apply (U.code_bound K P nz h a r F (fun _ hz => hz.1)).trans
  have b : 0 ≤ B := by have := span_pos d.r; exact (by positivity : 0 ≤ 1/span d.R).trans r
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg b _)
  have cond (f : Index V W path → ℤ) (hf : f ∈ U.codes K F) :
      p.Holds f ∧ q.Holds f ∧ ∀ i ∈ P.dom, f i ∈ d.range := by
    simp only [codes,mem_image,mem_filter,F] at hf
    obtain ⟨z,⟨hs,_,hp,hq⟩,rfl⟩ := hf
    exact ⟨hp,hq,fun i _ => U.read_range K hs i⟩
  have t := Pin.count_pair p q (U.codes K F) P.dom d.range ip iq ne
    (fun f hf => (cond f hf).1) (fun f hf => (cond f hf).2.1)
    (fun f hf => (cond f hf).2.2)
  rw [P.dom_size] at t
  exact_mod_cast t

#print axioms pair_bound
end Windows

end Cut.MixWeight
