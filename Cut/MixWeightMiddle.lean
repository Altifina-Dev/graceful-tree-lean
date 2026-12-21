import Cut.MixWeightPrefix
import Cut.MixWeightWindows

/-! Window coordinates are independent after conditioning on the
component offset. At middle offsets they have a uniform lower
bound everywhere in the original rank interval. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def Middle (R e : ℤ) := R ≤ 4*e ∧ 4*e ≤ 3*R

def fraction (R : ℤ) :=
  (((offsets R).filter (Middle R)).card : ℝ)/span R

theorem third {R : ℤ} (h : 12 ≤ R) : 1/3 < fraction R := by
  have eq : (offsets R).filter (Middle R) = Ico ((R+3)/4) (3*R/4+1) := by
    ext x
    simp only [mem_filter,mem_offsets,Middle,mem_Ico]
    omega
  have b : R+1 < 3*(((offsets R).filter (Middle R)).card : ℤ) := by
    rw [eq,Int.card_Ico]
    omega
  unfold fraction
  rw [div_lt_div_iff₀ (by norm_num) (span_pos (by omega)),one_mul,mul_comm]
  unfold span
  exact_mod_cast b

namespace Draw
variable (d : Draw)

def entry (e : ℤ) :=
  (offset d.r).bind fun t => (uniform d.h).map (fun x => x+t-e)

theorem entry_avg (e : ℤ) (f : ℤ → ℝ) :
    (d.entry e).avg f = base d.H (fun x => mean d.R (fun t => f (x+t-e))) := by
  simp only [entry,Pick.Law.avg_bind,Pick.Law.avg_map]
  rw [avg_exchange _ _ (fun t x => f (x+t-e))]
  simp only [offset_avg]
  rfl

theorem entry_mass (e y : ℤ) :
    (d.entry e).avg (hit y) = sample d.H d.R (fun _ => 1/(d.H : ℝ)) y e := by
  rw [sample_eq,entry,Pick.Law.avg_bind,offset_avg]
  simp only [Pick.Law.avg_map]
  rfl

theorem entry_upper (e y : ℤ) : (d.entry e).avg (hit y) ≤ 1/(d.H : ℝ) := by
  rw [entry_mass,sample]
  have h := d.h
  have r := d.r
  have b : Point d.H (fun _ => 1/(d.H : ℝ)) (1/(d.H : ℝ)) :=
    fun _ _ => ⟨by positivity,le_rfl⟩
  have t := (b.interval (a := y+e-d.R) (b := y+e+1) (by positivity) (by omega)).2
  rw [div_le_iff₀ (span_pos r)]
  exact t.trans_eq (by unfold span; push_cast; ring)

theorem entry_lower (r : d.R < d.H) {e y : ℤ} (he : Middle d.R e) (hy : y ∈ ranks d.H) :
    1/(5*(d.H : ℝ)) ≤ (d.entry e).avg (hit y) := by
  let s := (ranks d.H).filter (fun x => y+e-d.R ≤ x ∧ x < y+e+1)
  have m : s = Ico (max 0 (y+e-d.R)) (min d.H (y+e+1)) := by
    ext x
    simp only [s,mem_filter,mem_ranks,mem_Ico]
    omega
  have b : d.R+1 ≤ 5*(s.card : ℤ) := by
    rw [m,Int.card_Ico]
    rw [mem_ranks] at hy
    unfold Middle at he
    omega
  have u : span d.R ≤ 5*(s.card : ℝ) := by unfold span; exact_mod_cast b
  rw [entry_mass,sample,band,sum_const,nsmul_eq_mul,le_div_iff₀ (span_pos d.r)]
  have h : 0 < (d.H : ℝ) := by exact_mod_cast d.h
  change 1/(5*(d.H : ℝ))*span d.R ≤ s.card*(1/(d.H : ℝ))
  field_simp
  linarith

#print axioms entry_lower
end Draw

end Cut.MixWeight
