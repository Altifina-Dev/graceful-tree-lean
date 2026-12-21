import Cut.PickRates
import Cut.PickEnvelope

/-!
The joint survival probabilities follow their prescribed products,
uniformly through the entire sequential selection.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical

variable {V R : Type*} [DecidableEq V] (P : Table V R)

structure Flight (q : ℕ → V → ℝ) (r : ℕ → R → ℝ) (H : ℕ → Finset V → ℝ)
    (m stop : ℕ) (C : ℝ) : Prop where
  scale : 1 ≤ C
  pos : 0 < m
  rate : ∀ i < stop, P.Rates (q i) (r i) C
  room : ∀ i ≤ stop, unit (q i)
  prob : ∀ i ≤ stop, unit (H i)
  initial : ∀ S, P.apart S → H 0 S = ∏ x ∈ S, q 0 x
  step : ∀ i < stop, ∀ x, m*(q i x-q (i+1) x) = P.demand x
  change : ∀ i < stop, ∀ S, m*(H i S - H (i+1) S) = P.hazard (r i) (H i) S

noncomputable def error (q : ℕ → V → ℝ) (H : ℕ → Finset V → ℝ) (i : ℕ) (S : Finset V) :=
  if P.apart S then |H i S - ∏ x ∈ S, q i x| else 0

variable {P} {q : ℕ → V → ℝ} {C η δ : ℝ} {r : ℕ → R → ℝ}
    {H : ℕ → Finset V → ℝ} {m stop b d M L : ℕ}

namespace Flight

theorem compare (h : P.Flight q r H m stop C) (sp : P.Sparse b d η) :
    Growth (P.error q H) card b m stop C (C*d*η+1/m) := by
  have cp := le_trans zero_le_one h.scale
  refine ⟨cp,?_,?_⟩
  · intro i hi S
    have qa := (h.room i hi).prod S
    have pa := h.prob i hi S
    rw [error]
    split
    · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ qa.1).trans pa.2,(sub_le_self _ pa.1).trans qa.2⟩
    exact zero_le_one
  intro i hi S z hz err
  have hs := sp.small
  have mp : 0 < (m : ℝ) := by exact_mod_cast h.pos
  have safe : i+1 ≤ stop := hi
  rw [error,error]
  split
  · next sep =>
      have haz := discrepancy (h.rate i hi) (h.prob i hi.le) sp sep hz
        (fun T ok e => by simpa only [error,if_pos ok] using err T e)
      have lossE := loss_error (h.room i hi.le) (h.room _ safe) sp.load mp (h.step i hi) S
      have hyp := (abs_sub _ _).trans (add_le_add lossE haz)
      rw [← h.change i hi S] at hyp
      let F (i : ℕ) := H i S - ∏ x ∈ S, q i x
      have eq := abs_sub_abs_le_abs_sub (F (i+1)) (F i)
      have scale := mul_le_mul_of_nonneg_left eq mp.le
      rw [← abs_of_nonneg mp.le,← abs_mul,abs_of_nonneg mp.le] at scale
      have id : (m : ℝ) * (F (i+1) - F i) =
          m * ((∏ x ∈ S, q i x) - ∏ x ∈ S, q (i+1) x) - loss (q i) P.demand S -
          (m * (H i S - H (i+1) S) - loss (q i) P.demand S) := by unfold F; ring
      rw [id] at scale
      unfold F at scale
      linarith only [hyp,scale]
  rw [sub_self,mul_zero]
  positivity

theorem track (h : P.Flight q r H (L*M) stop C) (sp : P.Sparse b d η)
    (wide : 3*(C*3^b+1) ≤ (L : ℝ)) (m : 0 < M) (run : stop ≤ L*M)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (tiny : C*d*η+1/((L*M : ℕ) : ℝ) ≤ δ^(2^L : ℕ))
    (i : ℕ) (hi : i ≤ stop) (S : Finset V) (ok : P.apart S) :
    |H i S - ∏ x ∈ S, q i x| ≤ δ*2^S.card := by
  have init (S) : P.error q H 0 S = 0 := by
    unfold error
    split
    · next f => simp [h.initial S f]
    rfl
  have est := (h.compare sp).envelope wide m init L d0 d1 tiny i (hi.trans run) hi S
  simpa only [error,if_pos ok] using est

end Flight

#print axioms Flight.track

end Cut.Pick.Table
