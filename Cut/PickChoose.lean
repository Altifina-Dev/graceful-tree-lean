import Cut.PickFuture
import Cut.PickConcLinear

/-!
Select a single list of compatible rows for all scores simultaneously.
This step starts with a fixed set of available objects.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R J : Type*} [DecidableEq V] {P : Table V R}
    {a : R → ℝ} {C A η K : ℝ} {b d m stop : ℕ}
    {p : ℕ → Law (Option R)} {q : ℕ → V → ℝ} {r : ℕ → R → ℝ}

theorem Smooth.jump {f : State V R → ℝ} (smooth : Smooth f a A K)
    (test : P.Test a A) (hk : 0 ≤ K) {i : ℕ} (draw : P.Draw (r i) m (p i))
    (sp : P.Sparse b d η) (s t : State V R) (ht : t ∈ (P.step (p i) s).supp) :
    |f t - f s| ≤ K * (A*(b+1)) := by
  obtain ⟨e,he,rfl⟩ := (Law.mem_map _).mp ht
  have pos := test.nonneg
  have none : |f s-f s| ≤ K*(A*(b+1)) := by rw [sub_self,abs_zero]; positivity
  cases e with
  | none => exact none
  | some e =>
    have mem := draw.allowed _ he
    have size : ((P.row e).card : ℝ) ≤ b := by exact_mod_cast sp.width _ mem
    rw [act,takeRow]
    split
    · have h : Agree (s.1 \ P.row e,e :: s.2) s (P.row e) := by
        intro x hx
        simp [hx]
      apply (smooth _ _ _ h).trans
      apply mul_le_mul_of_nonneg_left _ hk
      simp only [gap,score,List.map_cons,List.sum_cons,add_sub_cancel_right]
      linarith only [test.bound e mem,mul_le_mul_of_nonneg_left size pos]
    exact none

def jump (b : ℕ) (C A : ℝ) := 2*(amplification b C * (A*(b+1)))

theorem Plan.choose {k : ℕ} {B U H ε : ℝ} (t : P.Plan q r p m stop C)
    (sp : P.Sparse b d η) (time : stop ≤ m) (S : Finset V)
    (js : Finset J) (a : J → R → ℝ) (cost : ∀ j ∈ js, P.Test (a j) A)
    (hH : 1 ≤ H) (len : (stop:ℝ) ≤ U*H) (num : (js.card:ℝ) ≤ B*H^k)
    (u : 0 ≤ U) (bb : 0 ≤ B) (eps : 0 < ε) (big : concThreshold U (jump b C A) B k ε ≤ H) :
    ∃ y, P.Legal S y ∧
      ∀ j ∈ js, |score (a j) y - P.predict p stop (a j) 0 (S,[])| ≤ ε*H := by
  let laws := fun i => P.step (p i)
  let f := fun i x j => P.predict p stop (a j) i x
  have move (i) (hi : i < stop) (s) (_ : P.Legal S s) (y) (hy : y ∈ (laws i s).supp)
      (j) (hj : j ∈ js) : |f (i+1) y j - f i s j| ≤ jump b C A := by
    have bd := (t.smooth sp (cost j hj) time (i+1)).jump (cost j hj)
      (Real.exp_pos _).le (t.draw i hi) sp s
    have avg := (P.step (p i) s).abs_avg_sub_le bd
    rw [harmonic hi] at avg
    unfold f jump
    have diff := abs_sub_le (P.predict p stop (a j) (i+1) y)
      (P.predict p stop (a j) (i+1) s) (P.predict p stop (a j) i s)
    rw [abs_sub_comm (P.predict p stop (a j) (i+1) s)] at diff
    exact diff.trans (by linarith only [bd y hy,avg])
  obtain ⟨y,hy,finish⟩ := concentrate_linear laws js (fun _ => P.Legal S) f (S,[])
    (P.start S) (fun i hi _ h _ hy => h.step (t.draw i hi) hy)
    (fun _ hi s _ _ _ => harmonic hi s) move hH len num u bb eps big
  exact ⟨y,hy,by simpa only [f,final_score] using finish⟩

#print axioms Plan.choose

end
end Cut.Pick.Table
