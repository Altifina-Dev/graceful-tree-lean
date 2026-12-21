import Cut.ManyMarginal
import Cut.ManyRound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The low digit matchings can be required to use one common set of
first coordinates. This costs a factor of at most two per row. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

def size (r : ℕ) := 2*r+1
def Valid (r : ℕ) (u : Row) := u.Balanced ∧ ∀ i, col i u ∈ band r
def Partial (r : ℕ) (L : List Row) := Distinct L ∧ ∀ u ∈ L, Valid r u
def Agree (L M : List Row) :=
  ∀ u ∈ L, ∀ v ∈ M, u.x = v.x → u.y = v.y

structure Family (r : ℕ) (a : ℝ) (S : Finset (List Row)) : Prop where
  nonempty : S.Nonempty
  good : ∀ L ∈ S, Partial r L
  large : ∀ L ∈ S, (1-11*a)*size r ≤ L.length
  unique : ∀ L ∈ S, ∀ M ∈ S, Agree L M → L = M

variable {r : ℕ} {a : ℝ}

def unpack (T : Finset (Legal r)) := T.toList.map Subtype.val
def domain (T : Finset (Legal r)) := T.image fun e => entry e 0

theorem partial_of {T : Finset (Legal r)} (h : Matching edge a T) :
    Partial r (unpack T) := by
  constructor
  · intro i
    rw [unpack,List.map_map,List.nodup_map_iff_inj_on T.nodup_toList]
    intro e he f hf eq
    by_contra ne
    have d := h.2 _ (mem_toList.mp he) _ (mem_toList.mp hf) ne
    have x : (i,entry f i) ∈ edge e := mem_edge.mpr eq
    exact disjoint_left.mp d x (mem_edge.mpr rfl)
  intro u hu
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hu
  exact e.property

theorem same {T U : Finset (Legal r)} (h : domain T = domain U)
    (close : Agree (unpack T) (unpack U)) : T = U := by
  have sub {X Y : Finset (Legal r)} (eq : domain X = domain Y)
      (g : Agree (unpack X) (unpack Y)) : X ⊆ Y := by
    intro e he
    have hit : entry e 0 ∈ domain Y := eq ▸ mem_image_of_mem _ he
    obtain ⟨f,hf,ef⟩ := mem_image.mp hit
    have hx : e.val.x = f.val.x := congrArg Subtype.val ef.symm
    have hy := g _ (List.mem_map.mpr ⟨e,mem_toList.mpr he,rfl⟩)
      _ (List.mem_map.mpr ⟨f,mem_toList.mpr hf,rfl⟩) hx
    have id : e = f := determine (i:=0) (j:=1) (by decide) hx hy
    exact id.symm ▸ hf
  exact Subset.antisymm (sub h close)
    (sub h.symm (fun f hf e he eq => (close e he f hf eq.symm).symm))

theorem common {S : Finset (Finset (Legal r))} (ne : S.Nonempty)
    (ok : ∀ t ∈ S, Matching edge ((1-11*a)*size r) t) :
    ∃ B, Family r a B ∧ S.card ≤ 2^size r * B.card := by
  let fiber := fun (d : Finset (Cell r)) => S.filter fun T => domain T = d
  obtain ⟨d,_,maxi⟩ := exists_max_image univ (fun d => (fiber d).card) univ_nonempty
  have cover : S ⊆ univ.biUnion fiber := fun T ht =>
    mem_biUnion.mpr ⟨domain T,mem_univ _,mem_filter.mpr ⟨ht,rfl⟩⟩
  have cap := (card_le_card cover).trans (card_biUnion_le_card_mul _ fiber _ maxi)
  rw [card_univ,Fintype.card_finset,Fintype.card_coe,band_card] at cap
  let B := (fiber d).image unpack
  have count : B.card = (fiber d).card := by
    refine card_image_of_injOn ?_
    intro T _ U _ eq
    have g : Function.Injective (Subtype.val : Legal r → Row) := Subtype.val_injective
    have e := List.map_injective_iff.mpr g eq
    simpa using congrArg List.toFinset e
  have pos : 0 < (fiber d).card := Nat.pos_of_mul_pos_left ((card_pos.mpr ne).trans_le cap)
  refine ⟨B,⟨(card_pos.mp pos).image _,?_,?_,?_⟩,by rw [count]; exact cap⟩
  · intro L h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    exact partial_of (ok T (mem_filter.mp ht).1)
  · intro L h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    simpa only [unpack,List.length_map,length_toList] using (ok T (mem_filter.mp ht).1).1
  · intro L h M h' close
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨U,hu,rfl⟩ := mem_image.mp h'
    exact congrArg unpack (same ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm) close)

theorem log_count {R : Type} (q : Rate) (S : Finset (Finset R)) (m : ℝ)
    (lo : ∀ T ∈ S, m ≤ T.card) (prob : (1:ℝ)/2 ≤ ∑ t ∈ S, q.p^t.card) :
    m * (- Real.log q.p) - Real.log 2 ≤ Real.log S.card := by
  have upper : ∑ t ∈ S, q.p^t.card ≤ (S.card:ℝ) * Real.exp (m*Real.log q.p) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro t ht
    have h := lo t ht
    have := mul_le_mul_of_nonpos_right h (Real.log_nonpos q.pos.le q.le)
    exact (Real.exp_log (pow_pos q.pos t.card)).symm.trans_le (Real.exp_le_exp.mpr (by
      rwa [Real.log_pow]))
  have h := prob.trans upper
  have ne : S.card ≠ 0 := by
    intro e
    rw [e,Nat.cast_zero,zero_mul] at h
    norm_num at h
  have l := Real.log_le_log (by norm_num) h
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,
    Real.log_mul (by exact_mod_cast ne) (Real.exp_pos _).ne',Real.log_exp] at l
  linarith

#print axioms common
theorem large_log (t : ℝ) : ∃ n : ℕ, ∀ k : ℕ, n ≤ k → t ≤ Real.log k := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp t)
  refine ⟨n,?_⟩
  intro k hk
  have up : Real.exp t ≤ k := hn.le.trans (by exact_mod_cast hk)
  exact (Real.log_exp t).symm.trans_le (Real.log_le_log (Real.exp_pos _) up)

theorem low (a : ℝ) (ha : 0 < a) (small : 11*a ≤ 1) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      ∃ S, Family r a S ∧ (1-12*a)*size r*Real.log (size r) ≤ Real.log S.card := by
  obtain ⟨C,pc,N,h⟩ := many a ha
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨m,hm⟩ := large_log ((|Real.log C|+2*Real.log 2)/a)
  refine ⟨N+n+m+1,?_⟩
  intro r hr
  have cr : C ≤ size r := hn.le.trans (by exact_mod_cast (show n ≤ size r by unfold size; omega))
  have g : Fintype.card (Vertex r) = 3*size r := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,band_card]
    rfl
  obtain ⟨T,ne,valid,prob⟩ := h (size r) (by unfold size; omega) cr
    edge fraction (linear r) edge_card nonnegative (diffuse (by omega)) (full (by omega)) g
  obtain ⟨S,good,cap⟩ := common ne valid
  refine ⟨S,good,?_⟩
  have pos := pc.trans_le cr
  let q : Rate := ⟨C / size r,by positivity,div_le_one_of_le₀ cr pos.le⟩
  have count := log_count q T ((1-11*a)*size r) (fun _ ht => (valid _ ht).1) prob
  change _ * (-Real.log (C / size r)) - _ ≤ _ at count
  rw [Real.log_div pc.ne' pos.ne'] at count
  have pn : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ne
  have bound := Real.log_le_log pn (show (T.card:ℝ) ≤ 2^size r*S.card by exact_mod_cast cap)
  have ss : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr good.nonempty
  rw [Real.log_mul (by positivity) ss.ne',Real.log_pow] at bound
  have estimate := (div_le_iff₀ ha).mp (hm (size r) (by unfold size; omega))
  have one : (1:ℝ) ≤ size r := by exact_mod_cast (show 1 ≤ size r by unfold size; omega)
  have pay : (1-11*a)*Real.log C + 2*Real.log 2 ≤ Real.log (size r)*a := by
    have := mul_le_mul_of_nonneg_left (le_abs_self (Real.log C)) (sub_nonneg.mpr small)
    nlinarith [abs_nonneg (Real.log C)]
  linarith [mul_le_mul_of_nonneg_right pay pos.le,
    mul_le_mul_of_nonneg_right one (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]

#print axioms low

end
end Cut.Many
