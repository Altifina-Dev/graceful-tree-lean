import Cut.Sharp

/-! A uniform lower coefficient depending only on the shorter arm length.
It tends to pi squared divided by twelve. -/

namespace Cut.Spider
open List Real

noncomputable def coefficient (m : ℕ) :=
  gap (m+2) * m * ((m:ℝ)-1) / (2*(gap (m+2)+6))

variable {as : Arms} {c N a m : ℕ}

theorem lower_coefficient (h : Labeled as c N) (ha : a ≤ N) (_hm : 1 ≤ m)
    (balance : Balanced as m) :
    coefficient m * (as.length : ℝ)^2 ≤ (N:ℝ)*(1+(missed as c a : ℝ)) := by
  have he : as.flatten.length = N := by
    have := h.vertices.length_eq
    rw [length_cons,length_range] at this
    omega
  have hp := sharp h ha (L := m+2) (by omega) (fun xs hx => Nat.lt_succ_of_le (balance xs hx).2)
  have hg := gap_pos (L := m+2) (by omega)
  obtain ⟨hl,hh,_⟩ := pair_bounds balance
  have hn : (m:ℝ) * as.length ≤ (N:ℝ) := by exact_mod_cast hl.trans he.le
  have hx : ((m:ℝ) - 1) * as.length ≤ 2 * ((pairs as : ℝ) + 1) := by
    have hx₀ : (m:ℝ) ≤ 2 * ((m/2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
    have hx₁ : ((m/2 : ℕ) : ℝ) * as.length ≤ (pairs as : ℝ) := by exact_mod_cast hh
    nlinarith only [mul_le_mul_of_nonneg_right hx₀ (show (0:ℝ) ≤ as.length by positivity),hx₁]
  unfold coefficient
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = (m:ℝ) * as.length * (gap (m+2) * (((m:ℝ)-1) * as.length)) := by ring
    _ ≤ (m:ℝ) * as.length * (gap (m+2) * (2 * ((pairs as : ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hg.le) (by positivity)
    _ = (m:ℝ) * as.length * 2 * (gap (m+2) * ((pairs as : ℝ)+1)) := by ring
    _ ≤ (N:ℝ)*2 * ((gap (m+2)+6) * (1+(missed as c a : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hn (by norm_num)) hp (by positivity) (by positivity)
    _ = _ := by ring

open G57
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem model_coefficient {f m : ℕ} (ht : G.IsTree) (tree : Model G f m)
    (hm : 1 ≤ m) {r : ℕ} (hr : Attains G r) :
    let N := Fintype.card V - 1
    coefficient m * (f:ℝ)^2 ≤ (N:ℝ)*(1+(r:ℝ)) := by
  obtain ⟨c,as,hf,hb,hv,he⟩ := tree
  obtain ⟨g,j,hg,hj,rfl⟩ := hr
  let bs := as.map (map (value g))
  have hl : Labeled bs (value g c) (Fintype.card V - 1) := by
    constructor
    · have h := (hv.map (value g)).trans (labels g)
      rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega]
      simpa only [bs,map_flatten,map_cons] using h
    · rw [show bs = as.map (map (value g)) from rfl, read_arms,map_map]
      have h := (he.map (edgeLength g)).trans (differences ht hg)
      rw [map_map] at h
      exact h
  have bal : Balanced bs m := by
    intro xs hx
    obtain ⟨ys,hy,rfl⟩ := mem_map.mp hx
    rw [length_map]
    exact hb ys hy
  have h := lower_coefficient hl (a := j+1) (by omega) hm bal
  unfold missed bs at h
  rw [length_map,hf,read_arms,crossing g G j _ he] at h
  exact h

theorem sigma_coefficient {f m : ℕ} (ht : G.IsTree) (tree : Model G f m)
    (hm : 1 ≤ m) (r : ℕ) (hr : sigma G = ↑r) :
    let N := Fintype.card V - 1
    coefficient m * (f:ℝ)^2 ≤ (N:ℝ)*(1+(r:ℝ)) := by
  classical
  unfold sigma at hr
  split at hr
  next h =>
    obtain rfl := ENat.coe_inj.mp hr
    exact model_coefficient ht tree hm (Nat.find_spec h)
  next => simp at hr

end Cut.Spider

#print axioms Cut.Spider.sigma_coefficient
