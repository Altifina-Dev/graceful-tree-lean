import Cut.DictIntervalRows
import Cut.DictMenus

/-!
Interval repair from the bounded dictionary. Even after a set of
positions is removed, each surviving seed prescribes a pair of legal
disjoint offers that can be forced by at most six menu choices.
-/

namespace Cut.Dict.Triangle
open Finset

def companions (M : ℕ) (v : Tag) (u : ℤ) := ({first M v u,second M v u} : Finset Tag)

theorem companions_size (M : ℕ) (v : Tag) (u : ℤ) : (companions M v u).card = 2 := by
  have hn : first M v u ≠ second M v u := fun h => v.1.ordered.2.2 (congrArg Prod.fst h)
  simp [companions,hn]

variable {M K B : ℕ} {dict : Tag → Finset ℤ}

theorem force_pair (lib : Library (system M K) 50 3 B dict)
    (Q : Finset Tag) (sub : Q ⊆ tags M K) (sz : Q.card = 2) :
    ∃ (f : Q → ℤ) (U : Finset Tag) (g : ∀ x ∈ U, Tag × ℤ),
      (∀ a : Q, f a ∈ dict a) ∧ U.card ≤ 6 ∧ Forces (system M K) dict Q f U g ∧
        (U.pi (offers (system M K) dict)).card ≤ (B+50)^6 := by
  have compatible : Compatible Q (system M K).target := by
    intro i _ j _ ne
    change Disjoint ({i} : Finset Tag) {j}
    simpa using ne.symm
  obtain ⟨f,inD,joint⟩ := lib.simultaneous sub (by omega) compatible
  obtain ⟨U,g,small,fixed⟩ := force sub inD joint
    (fun a => lib.width _ (sub a.property) _ (inD a))
  rw [sz] at small
  refine ⟨f,U,g,inD,small,fixed,finite_choices _ _ small (by omega) ?_⟩
  intro i
  exact lib.menu_bound (target_bound M K) i

theorem terminal (lib : Library (system M K) 50 3 B dict)
    (hk : 2000 ≤ K) (hm : 100*K ≤ M) (bad : Finset Tag)
    (v : Tag) (hv : |v.2| ≤ (M : ℤ)) :
    ∃ good : Finset ℤ, K ≤ 200*(good.card + bad.card) ∧
      ∀ u ∈ good, v.2+(first M v u).2+(second M v u).2 = 0 ∧
        Closer M K v (first M v u) ∧ Closer M K v (second M v u) ∧
        Disjoint (companions M v u) bad ∧
        ∃ (f : companions M v u → ℤ) (U : Finset Tag) (g : ∀ x ∈ U, Tag × ℤ),
          (∀ a : companions M v u, f a ∈ dict a) ∧ U.card ≤ 6 ∧
          Forces (system M K) dict (companions M v u) f U g ∧
          (U.pi (offers (system M K) dict)).card ≤ (B+50)^6 := by
  let good := (seeds M K v).filter (fun u => first M v u ∉ bad ∧ second M v u ∉ bad)
  refine ⟨good,(seeds_count M v hk).trans (Nat.mul_le_mul_left _ (losses _ _ _ _)),?_⟩
  intro u hu
  obtain ⟨hit,hl,hr⟩ := mem_filter.mp hu
  obtain ⟨a,b⟩ := closer hv hk hm hit
  have sub : companions M v u ⊆ tags M K :=
    insert_subset a.1 (singleton_subset_iff.mpr b.1)
  refine ⟨row_sum M v u,a,b,disjoint_left.mpr ?_,force_pair lib _ sub (companions_size ..)⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hl
  · rw [mem_singleton.mp hx]
    exact hr

/-- K can be the integer part of M/J for any fixed J at least 100.
The bound on the number of offers per position then depends on J
alone. -/
theorem at_scale {J : ℕ} (hj : 100 ≤ J) (large : 160800*J ≤ M) :
    let k := M/J
    2000 ≤ k ∧ 100*k ≤ M ∧ ∃ dict : Tag → Finset ℤ,
      Library (system M k) 50 3 (bound 9 (200*(2*J)) 50 3) dict ∧
      (∀ x, (offers (system M k) dict x).card ≤ 1080000*J+51) ∧
      ∀ a ∈ tags M k, ∀ t ∈ dict a, a.2 + (first M a t).2 + (second M a t).2 = 0 ∧
        Closer M k a (first M a t) ∧ Closer M k a (second M a t) := by
  intro k
  have pos : 0 < J := by omega
  have hk : 2000 ≤ k := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have hm : 100*k ≤ M := (Nat.mul_le_mul_right k hj).trans (Nat.mul_div_le _ _)
  have hd : M ≤ 2*J*k := by
    have hu : M < J*(k+1) := Nat.lt_mul_div_succ _ pos
    have hl := Nat.le_mul_of_pos_right J (show 0 < k by omega)
    rw [Nat.mul_add,mul_one] at hu
    rw [Nat.mul_assoc]
    omega
  obtain ⟨d,lib,_,valid,_⟩ := interval_dictionary hk hm hd (by omega)
  refine ⟨hk,hm,d,lib,?_,valid⟩
  intro x
  have h := lib.menu_bound (target_bound M k) x
  unfold bound at h
  omega

#print axioms terminal
#print axioms at_scale

end Cut.Dict.Triangle
