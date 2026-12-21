import Cut.CountPower
import Cut.CountUniform
import Cut.ManyLimit
import Mathlib.Tactic.FieldSimp

/-!
Theorems 1.3 and 18.1. Counts use the edge sets on the label
interval. The Sharp conclusions also contain lower bounds with
common data, in the precise sense of Family and FineLabel.
-/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

variable {X : ℕ → Example.{u}} {β : ℝ} {q s b : ℕ → ℕ}

def Coefficient (X : ℕ → Example.{u}) (b : ℕ → ℕ) (c : ℝ) :=
  Tendsto (fun n => log (b n) / ((X n).N * log (X n).N)) atTop (𝓝 c)

theorem Sharp.coefficient (h : Sharp X q s b)
    (large : Tendsto (fun n => (X n).N) atTop atTop)
    (pos : ∀ᶠ i in atTop, 1 ≤ s i)
    (pow : Tendsto (fun i => log (s i) / log (X i).N) atTop (𝓝 β)) :
    Coefficient X b ((1+β)/2) := by
  have limit := h.1.mul (((tendsto_const_nhds (x := (1 : ℝ))).add pow).div_const 2)
  rw [one_mul] at limit
  apply limit.congr'
  filter_upwards [large.eventually (eventually_ge_atTop 2),pos] with i hi hp
  have posn : (1 : ℝ) < (X i).N := by exact_mod_cast (show 1 < (X i).N by omega)
  have nn := zero_lt_one.trans posn
  have ss : (0 : ℝ) < s i := Nat.cast_pos.mpr hp
  have logn := log_pos posn
  have logs : 0 < log ↑(X i).N + log ↑(s i) :=
    add_pos_of_pos_of_nonneg logn (log_nonneg (by exact_mod_cast hp))
  change log (b i) / target (X i).N (s i) * ((1+log (s i)/log (X i).N)/2) =
    log (b i) / ((X i).N * log (X i).N)
  rw [target,log_mul nn.ne' ss.ne']
  field_simp

theorem Sharp.alpha_coefficient (h : Sharp X q (fun _ => 1) b)
    (large : Tendsto (fun n => (X n).N) atTop atTop) :
    Coefficient X b (1/2) := by
  simpa using h.coefficient large (Eventually.of_forall fun _ => le_rfl) (β := 0)
    (by simp)

theorem Allows.alpha (h : Allows X (fun _ => 0))
    (near : Comparable X (fun _ => 0)) :
    Sharp X (fun _ => 0) (fun _ => 1) (fun n => (X n).A) := by
  simpa [Example.s,Example.Gq,Example.A,Cut.Count.alpha] using h.agreement near

theorem Power.graceful (h : Power X β) (hb : β < 1/2) :
    Coefficient X (fun n => (X n).G) ((1+β)/2) := by
  have sp := (h.zero hb).1
  apply sp.graceful.coefficient h.1 _ h.2
  filter_upwards [sp.large] with i hi
  exact le_trans (by decide : 1 ≤ 2) ((X i).size hi).2.1

theorem subpolynomial (h : Power X 0) :
    Coefficient X (fun n => (X n).A) (1/2) ∧ Coefficient X (fun n => (X n).G) (1/2) := by
  refine ⟨((h.zero (by norm_num)).alpha (subpoly h)).alpha_coefficient h.1,?_⟩
  simpa using h.graceful (by norm_num)

theorem spiders (h : Power X β) (hb : β < 1/2)
    (star : ∀ᶠ n in atTop, (X n).D = (X n).f) :
    Coefficient X (fun n => (X n).A) (1/2) ∧ Coefficient X (fun n => (X n).G) ((1+β)/2) := by
  refine ⟨?_,h.graceful hb⟩
  have near : Comparable X (fun _ => 0) := by
    refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
    filter_upwards [star] with i hi
    simp [Example.e,hi]
  exact ((h.zero hb).alpha near).alpha_coefficient h.1

#print axioms Sharp.coefficient
#print axioms Allows.alpha
#print axioms subpolynomial
#print axioms spiders

end Cut.Count
