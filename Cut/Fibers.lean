import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
Two families of residue classes for the interval construction.
Class t matches the three columns in residues (t,t,-2t) modulo P*Q.
For any missing x the other two columns have coefficients 1 and c
up to order. All indices on the horizontal list are disjoint from all
indices on the vertical list. For every x and every pair of prescribed
lists there is an entire progression of available pairs.
-/

namespace Cut.Fibers

abbrev P : ℤ := 16777215
abbrev Q : ℤ := 16777217
abbrev R : ℤ := P * Q
abbrev Mode (c : ℤ) := c = 1 ∨ c = -2
abbrev Index (i : ℤ) := 0 ≤ i ∧ i < 80
def Off (e : ℤ) : Prop := e = 0 ∨ e = 1 ∨ e = 3

def Horiz (i t : ℤ) : Prop := ∃ e, Off e ∧ t % P = 10*i + e
def Used (t : ℤ) : Prop := ∃ i, Index i ∧ Horiz i t
def Vert (i t : ℤ) : Prop := t % Q = i ∧ ¬Used t

variable {i j c : ℤ}

theorem uniqueH (t : ℤ) (a : Horiz i t) (b : Horiz j t) : i = j := by
  obtain ⟨e,he,h⟩ := a
  obtain ⟨d,hd,h'⟩ := b
  unfold Off at he hd
  omega

theorem uniqueV (t : ℤ) (a : Vert i t) (b : Vert j t) : i = j :=
  a.1.symm.trans b.1

theorem disjoint (t : ℤ) (hi : Index i) (a : Horiz i t) (b : Vert j t) : False :=
  b.2 ⟨i,hi,a⟩

theorem apart (x a b d : ℤ) (hd : 1 ≤ d ∧ d ≤ 3) (mode : Mode c)
    (ha : (c*a+x+0) % P = 0) (hb : (c*b+x+d) % P = 0)
    (sa : 0 ≤ a % P ∧ a % P ≤ 793) (sb : 0 ≤ b % P ∧ b % P ≤ 793) :
    c*(a%P-b%P) = d := by
  unfold P at *
  rcases mode with rfl | rfl <;> omega

theorem limits (a i p : ℤ) (hi : Index i) (hp : Off p) (e : a % P = 10*i+p) :
    0 ≤ a % P ∧ a % P ≤ 793 := by
  unfold Off at hp
  unfold Index at hi
  omega

/-- Neither a translate of the reflected pattern nor a translate
of the pattern divided by two can lie entirely inside the used set. -/
theorem avoiding (x : ℤ) (mode : Mode c) :
    ∃ e, Off e ∧ ∀ s : ℤ, (c*s + x + e) % P = 0 → ¬ Used s := by
  by_contra h
  have hit (e : ℤ) (he : Off e) :
      ∃ s : ℤ, (c*s + x + e) % P = 0 ∧ Used s := by
    by_contra bad
    exact h ⟨e,he,fun s hs u => bad ⟨s,hs,u⟩⟩
  obtain ⟨a,ha,i,hi,p,hp,hpa⟩ := hit 0 (by left; rfl)
  obtain ⟨b,hb,j,hj,q,hq,hqb⟩ := hit 1 (by right; left; rfl)
  obtain ⟨d,hd,k,hk,r,hr,hrd⟩ := hit 3 (by right; right; rfl)
  have ab := apart x a b 1 (by decide) mode ha hb
    (limits a i p hi hp hpa) (limits b j q hj hq hqb)
  have ad := apart x a d 3 (by decide) mode ha hd
    (limits a i p hi hp hpa) (limits d k r hk hr hrd)
  clear ha hb hd hi hj hk
  rw [hpa,hqb] at ab
  rw [hpa,hrd] at ad
  clear hpa hqb hrd
  unfold Off at hp hq hr
  rcases mode with rfl | rfl <;> omega

/-- An elementary simultaneous congruence using Q=P+2. -/
theorem both (x : ℤ) (hj : Index j) (mode : Mode c) :
    ∃ s : ℤ, (c*s + x) % P = 0 ∧ s % Q = j := by
  let a := if c = 1 then -x else 8388608*x
  let s := a + P * (8388608*(j-a))
  refine ⟨s, ?_, ?_⟩
  · rcases mode with rfl | rfl <;> simp only [s, a, P, if_true,
      show (-2:ℤ) ≠ 1 by decide, if_false] <;> omega
  · unfold Index at hj
    dsimp only [s, P, Q]
    omega

theorem classes (x : ℤ) (hi : Index i) (hj : Index j) (mode : Mode c) :
    ∃ s : ℤ, Vert j s ∧ Horiz i (-x - c*s) := by
  obtain ⟨e,he,free⟩ := avoiding (x+10*i) mode
  obtain ⟨s,h,h'⟩ := both (x+10*i+e) hj mode
  refine ⟨s, ⟨h',free s (by rw [add_assoc]; exact h)⟩, e,he, ?_⟩
  unfold Index at hi
  unfold Off at he
  unfold P at *
  omega

theorem progression (x : ℤ) (hi : Index i) (hj : Index j) (mode : Mode c) :
    ∃ s : ℤ, ∀ u : ℤ,
      Vert j (s+R*u) ∧ Horiz i (-x-c*(s+R*u)) := by
  obtain ⟨s,⟨hs,hu⟩,e,he,h⟩ := classes x hi hj mode
  refine ⟨s,fun u => ⟨⟨?_,?_⟩,e,he,?_⟩⟩
  · unfold R P Q at *
    omega
  · rintro ⟨a,ha,b,hb,h'⟩
    apply hu
    refine ⟨a,ha,b,hb,?_⟩
    unfold R P Q at *
    omega
  · unfold R P Q at *
    rcases mode with rfl | rfl <;> omega

end Cut.Fibers

#print axioms Cut.Fibers.progression
