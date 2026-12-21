import Cut.ScaleHighPlan
import Mathlib.Data.Nat.Log

/-!
Select the largest admissible power of two and record uniform
estimates for the next steps of the construction. All parameters
here have the divided units of the paper. Slot depths use twice
those units.
-/

namespace Cut.ScaleHigh

def minSites : ℤ := radix*2^90

structure Chosen (k S : ℤ) : Prop where
  large : Large S
  lower : radix*S ≤ k
  upper : k < 2*radix*S

def a0 (S : ℤ) := 11*S/8
def b0 (P S : ℤ) := P-a0 S
def Q0 (P S : ℤ) := P-2*a0 S
def R (S : ℤ) := 3*T S/2-2*a0 S
def groups (S : ℤ) := mu S / 1000000000000
def componentLimit (k S : ℤ) := k / (15000*mu S)

variable {S k h m n : ℤ}

theorem select_scale (big : minSites ≤ k) : ∃ S, Chosen k S := by
  let n := (k/radix).toNat
  have hn : 2^90 ≤ n := by
    unfold minSites radix at big
    norm_num at big ⊢
    unfold n radix
    omega
  have nz : n ≠ 0 := by omega
  let j := Nat.log 2 n
  have hj : 90 ≤ j := (Nat.le_log_iff_pow_le (by decide : 1 < 2) nz).mpr hn
  have lo : (2:ℤ)^j ≤ ↑n := by exact_mod_cast Nat.pow_log_le_self 2 nz
  have hi : (n : ℤ) < 2^(j+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hi
  refine ⟨_,Large.of_exponent hj,?_,?_⟩ <;>
    unfold minSites radix at big <;> unfold n radix at lo hi <;> unfold radix <;>
      norm_num at big <;> omega

theorem Chosen.largest (c : Chosen k S) {s : ℤ} (d : Dyadic s) (fit : radix*s ≤ k) :
    s ≤ S := by
  by_contra! e
  have := c.large.dyad.gap d e
  have := c.upper
  unfold radix at *
  omega

theorem Large.mu_min (a : Large S) : 100000000000 ≤ mu S := by
  have := a.big
  unfold mu radix
  omega

theorem Chosen.mu_lower (c : Chosen k S) : radix^2*mu S ≤ k := by
  have := c.lower
  unfold mu
  unfold radix at *
  norm_num
  omega

theorem Chosen.mu_upper (c : Chosen k S) : k ≤ 4*radix^2*mu S := by
  have := c.upper
  have := c.large.big
  unfold mu
  unfold radix at *
  norm_num
  omega

theorem Chosen.mu_at_least (c : Chosen k S) (le : 4*radix^2*m ≤ k) : m ≤ mu S := by
  have := c.mu_upper
  unfold radix at *
  norm_num at le this
  omega

theorem Chosen.order (c : Chosen k S) (hb : h ≤ 200*k) :
    h ≤ 800*radix^2*mu S := by
  have := c.mu_upper
  unfold radix at *
  norm_num at this ⊢
  omega

theorem Large.divisible (a : Large S) : 8 ∣ S := by
  have big := a.big
  obtain ⟨j,rfl⟩ := a.dyad
  have lo : 3 ≤ j := by
    by_contra! b
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show j ≤ 2 by omega)
    norm_num at this
    omega
  exact pow_dvd_pow (2:ℤ) lo

theorem Large.base (a : Large S) : 8*a0 S = 11*S := by
  have := a.divisible
  unfold a0
  omega

theorem Large.boundary (a : Large S) : 4*R S = 6133*S := by
  have := a.base
  unfold R T
  omega

theorem depth_cut (P S : ℤ) : 2*(Q0 P S-R S) = 2*P-3*T S := by
  unfold Q0 R T
  omega

theorem Large.room (a : Large S) :
    142*T S < 100*R S ∧ R S < 2*T S ∧ 0 < a0 S ∧ 100*a0 S < R S := by
  have := a.base
  have := a.boundary
  have := a.big
  unfold T
  omega

theorem Chosen.tasks (c : Chosen k S) : 10*R S < k-3*S := by
  have := c.lower
  have := c.large.boundary
  have := c.large.big
  unfold radix at *
  omega

theorem Chosen.outside (c : Chosen k S) : 6*(3*S) < k := by
  have := c.lower
  have := c.large.big
  unfold radix at *
  omega

theorem Plan.slot_count {ss : List Slot} {rows : List Leaf} (p : Plan S ss rows) :
    (ss.length : ℤ) + 2*(2*mu S+1) ≤ 5000*mu S := by
  have := p.size
  have := p.large.mu_min
  omega

theorem Large.closure_count (a : Large S) (le : m ≤ 5000*mu S) :
    2*(3+8*groups S+3000000*mu S+m) < 10000000*mu S ∧ 10000000*mu S < 3*S := by
  have := a.mu_min
  unfold groups
  unfold mu radix at *
  omega

theorem Large.group_bands (a : Large S) (hg : 2000000000000 ≤ mu S) :
    0 < groups S ∧ mu S ≤ 2000000000000*groups S ∧
      13*16*(20*groups S+16)*1000000 < mu S := by
  have := a.mu_min
  unfold groups
  omega

theorem Chosen.component (c : Chosen k S) :
    0 < componentLimit k S ∧ componentLimit k S ≤ 4*radix^2 ∧
    3*(5000*mu S)*componentLimit k S ≤ k ∧
    200*k < 3000000*mu S*(componentLimit k S+1) := by
  have pos := c.large.mu_min
  have lower := c.mu_lower
  have upper := c.mu_upper
  let M := 15000*mu S
  have mp : 0 < M := by unfold M; omega
  have rem := Int.emod_nonneg k mp.ne'
  have small := Int.emod_lt_of_pos k mp
  have eq := Int.emod_add_mul_ediv k M
  change k%M+M*componentLimit k S = k at eq
  have eq' : M = 15000*mu S := rfl
  have lo : M ≤ k := by unfold radix at lower; norm_num at lower; omega
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! b
    have := mul_nonpos_of_nonneg_of_nonpos mp.le b
    omega
  · by_contra! b
    have := mul_lt_mul_of_pos_left b mp
    rw [eq',mul_assoc] at this
    rw [eq'] at eq
    unfold radix at upper this
    norm_num at upper this
    nlinarith
  · rw [show 3*(5000*mu S) = M by omega]
    omega
  · rw [show 3000000*mu S = 200*M by omega,mul_assoc,mul_add,mul_one]
    omega

#print axioms select_scale
#print axioms Chosen.component
#print axioms Large.room

end Cut.ScaleHigh
