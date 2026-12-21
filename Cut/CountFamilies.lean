import Cut.CountStages
import Cut.LowerCount

/-! A common choice of data, with an accuracy tending to one.
The f and q in the hypotheses are those of the given tree, without
a restriction on its shape. -/

noncomputable section
namespace Cut.Count
open G57 Filter Real
open scoped Topology Classical
universe u

structure Family (X : Example.{u}) where
  r : ℕ
  j : ℕ
  fixed : X.V → ℕ

namespace Family

variable {Y : Example.{u}}

def size (F : Family Y) := fine_pinned Y.T F.j F.fixed F.r

theorem le_budget (F : Family Y) {q : ℕ} (h : F.r ≤ q) : F.size ≤ Y.Gq q :=
  (fine_pinned_le Y.T F.j F.fixed F.r).trans (pinned_le Y.T h)

theorem le_total (F : Family Y) : F.size ≤ Y.G :=
  (F.le_budget le_rfl).trans (budget_le Y.T F.r)

theorem exists_label (F : Family Y) (hp : 0 < F.size) :
    ∃ f : Label Y.V, Realizes Y.T f ∧ fixes Y.T F.j F.fixed F.r f ∧
      FineLabel Y.T f F.j F.r := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hp
  obtain ⟨f,hf,_⟩ := (mem_classes Y.T).mp hs
  exact ⟨f,hf⟩

end Family

def target (N s : ℕ) := (N : ℝ)/2 * log ((N : ℝ)*s)

def Good (Y : Example.{u}) (q a : ℕ) (F : Family Y) : Prop :=
  F.r ≤ q ∧ a * F.r ≤ Y.s q ∧ 0 < F.size ∧
    (1-1/(a : ℝ)) * target Y.N (Y.s q) ≤ log F.size

variable {X : ℕ → Example.{u}} {q : ℕ → ℕ}

theorem Allows.approx (h : Allows X q) {a : ℕ} (ha : 2 ≤ a) :
    ∀ᶠ n in atTop, ∃ F : Family (X n), Good (X n) (q n) a F := by
  obtain ⟨C,_,run⟩ := lower_fine_count.{u} a ha
  filter_upwards [h.1.large,h.1.first C,h.second C] with i hi hi' hcost
  have small := (X i).small_s hi (q i)
  obtain ⟨r,j,g,_,hr,pos,rich⟩ := run (X i).T (X i).tree (X i).order
    rfl ((X i).size hi).1 small.1 small.2 hi'
  have pr := hr hcost
  refine ⟨⟨r,j,g⟩,?_,pr,pos,?_⟩
  · have := (Nat.mul_le_mul_right r ha).trans pr
    change r ≤ q i
    unfold Example.s at this
    omega
  · unfold target
    rw [← mul_assoc]
    exact rich

theorem Allows.families (h : Allows X q) :
    ∃ (F : ∀ i, Family (X i)) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => ((F n).r : ℝ) / (X n).s (q n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (F n).r ≤ q n ∧ 0 < (F n).size ∧
        (1-ε n) * target (X n).N ((X n).s (q n)) ≤ log (F n).size := by
  obtain ⟨a,ha,good⟩ := stages (P := fun a n => ∃ F, Good (X n) (q n) a F)
    (fun _ ha => h.approx ha)
  let F (i : ℕ) : Family (X i) :=
    if e : ∃ f, Good (X i) (q i) (a i) f then e.choose else ⟨0,0,fun _ => 0⟩
  have prop : ∀ᶠ i in atTop, 2 ≤ a i ∧ Good (X i) (q i) (a i) (F i) := by
    filter_upwards [good] with i hi
    refine ⟨hi.1,?_⟩
    rw [show F i = hi.2.choose by simp only [F,dif_pos hi.2]]
    exact hi.2.choose_spec
  have lim : Tendsto (fun n => 1 / (a n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ha)
  refine ⟨F,_,lim,tendsto_const_nhds.squeeze' lim (Eventually.of_forall fun _ => by positivity) ?_,
    prop.mono (fun _ hi => ⟨hi.2.1,hi.2.2.2⟩)⟩
  filter_upwards [prop] with i hi
  have hs : 0 < (X i).s (q i) := by unfold Example.s; omega
  have hp : 0 < a i := by have := hi.1; omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hi.2.2.1

#print axioms Allows.families

end Cut.Count
