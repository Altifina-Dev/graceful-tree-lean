import Cut.SiteStock

/-!
Interface for the smaller tree. The omitted vertices and all as yet
unused leaves must fill the same interval on both lists up to a shift.
The list of lengths includes zero at the root.
-/

namespace Cut.Piles

open G57 Finset List Restore.Signed Compress
open scoped Classical

variable {V : Type*} [Fintype V]

structure Small (T : Rooting V) (w x : V) (A : Finset V) (χ : V → Bool)
    (t weight : V → ℕ) (C K u : ℕ) : Prop
    extends Rich A χ (χ T.root) t weight C K u where
  size : Fintype.card V ≤ 300*A.card
  order : Fintype.card V ≤ u
  start : T.root ∈ A
  first : T.parent w = T.root
  second : T.parent x = w
  apart : w ≠ T.root ∧ x ≠ w ∧ x ≠ T.root
  proper : Proper T χ

def Exterior (T : Rooting V) (x : V) (A : Finset V) (t : V → ℕ) (u n : ℕ) : Prop :=
  ∃ (I : ℕ) (a Q : ℤ) (f : V → Anchor) (rs : List Payment)
    (m : ℕ) (hi : Fin m → Bool) (off : Fin m → ℤ),
    (∀ z, mag (f z).x ≤ I ∧ (4 : ℤ) ∣ (f z).x) ∧
    (∀ z, z ∉ A → z ≠ x → (f z).high = true ∧ (f z).x ≠ 0) ∧
    Function.Injective (old f a Q) ∧
    ((copies A t).map (old f a Q)).Perm (rs.map Prod.fst ++ univ.toList.map
      (fun v => Hall.Placement.parent a Q (hi v) (off v))) ∧
    (univ.toList.map (old f a Q) ++ rs.map Prod.snd ++
      (Icc (a + I) (a + Q - I)).toList).Perm (line n) ∧
    (univ.toList.map (cost T (old f a Q)) ++ rs.map fee ++
      (Icc (I : ℤ) (Q - I)).toList).Perm (line n) ∧
    ∃ D μ q S b E G c, Stock hi off I (u - Fintype.card V) Q D μ q S b E G c

universe u

def Place (C K : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (T : Rooting V) (w x : V) (A : Finset V)
    (χ : V → Bool) (t weight : V → ℕ) (u n : ℕ),
    Small T w x A χ t weight C K u →
    n = u + ∑ v ∈ A, t v → Exterior T x A t u n

theorem combine_columns {all small added outside inside interval : List ℤ} {n : ℕ}
    (restore : all.Perm (small ++ added)) (fill : (added ++ inside).Perm interval)
    (old : (small ++ outside ++ interval).Perm (line n)) :
    (all ++ (outside ++ inside)).Perm (line n) := by
  refine (restore.append_right _).trans (Perm.trans ?_ old)
  simp only [List.append_assoc]
  exact ((perm_append_comm_assoc _ _ _).trans (fill.append_left _)).append_left _

theorem Stock.quota {m I l D μ q : ℕ} {a Q S b E : ℤ} {G : Finset ℤ}
    {c : ℤ → ℕ} {hi : Fin m → Bool} {off : Fin m → ℤ}
    (p : Stock hi off I l Q D μ q S b E G c)
    (count : (Icc (a + I) (a + Q - I)).card = m + l) :
    (Fintype.card (Fin m) : ℤ) + l = Q - 2 * (I : ℤ) + 1 := by
  rw [Int.card_Icc] at count
  rw [Fintype.card_fin]
  have h := p.upper
  have g := p.wide
  unfold ceiling at h
  omega

end Cut.Piles
