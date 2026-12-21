import Cut.LayerSums
import Mathlib.Data.Nat.Sqrt

/-!
Numerical conditions for splitting the sums of a layer. The width w and
the excess q of the matching size over 2w are integers here. The exchange
radius is the integer square root of w*q, using the size after mergers.
-/

namespace Cut.Opening
open List Exchange

/-- Total absolute error from the ranks u,u+1,... in the given order. -/
def error (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x-u) + (u-x) + error (u+1) xs

theorem sum_estimate (u : ℕ) (xs : List ℕ) :
    2*xs.sum + xs.length ≤ 2*(xs.length*u) + xs.length*xs.length + 2*error u xs ∧
    2*(xs.length*u) + xs.length*xs.length ≤ 2*xs.sum + xs.length + 2*error u xs := by
  induction xs generalizing u with
  | nil => simp [error]
  | cons x xs ih =>
    have h := ih (u+1)
    simp only [sum_cons, length_cons, error, Nat.add_mul, Nat.mul_add,
      Nat.one_mul, Nat.mul_one] at h ⊢
    omega

/-- The leading term of twice the surplus is (2w+q)(q−1). -/
theorem surplus_estimate {t w q : ℕ} (ht : w ≤ t) (first y lower : List ℕ)
    (hx : first.length = 2*w+q) (hy : y.length = 2*w+q) (hz : lower.length = 2*w+q) :
    let E := error (t-w) first + error t y + error (2*t) lower
    let m := 2*w+q
    2*lower.sum + m*q ≤ 2*(first.sum+y.sum) + m + 2*E ∧
    2*(first.sum+y.sum) + m ≤ 2*lower.sum + m*q + 2*E := by
  intro E m
  have x := sum_estimate (t-w) first
  have y' := sum_estimate t y
  have z := sum_estimate (2*t) lower
  rw [hx] at x
  rw [hy] at y'
  rw [hz] at z
  have e : m*(t-w) + m*w = m*t := by rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  have e' : m*m = 2*(m*w)+m*q := by
    conv_lhs => rhs; unfold m
    rw [Nat.mul_add, Nat.mul_left_comm m 2]
  rw [Nat.mul_left_comm (2*w+q) 2 t] at z
  unfold m at e e' ⊢
  unfold E
  omega

/-- Explicit inequalities giving a legal exchange of floor(r/10) sums. -/
theorem surplus_range {w q E L S : ℕ} (hq : 20*q ≤ w)
    (hlarge : 300 ≤ Nat.sqrt (w*q)) (herr : 20*(2*w+q+2*E) ≤ w*q)
    (lo : 2*L+(2*w+q)*q ≤ 2*S+(2*w+q)+2*E)
    (hi : 2*S+(2*w+q) ≤ 2*L+(2*w+q)*q+2*E) :
    let r := Nat.sqrt (w*q)
    L+9*(r/10*r) ≤ S ∧ S ≤ L+11*(r/10*r) := by
  intro r
  have eq : (2*w+q)*q = 2*(w*q)+q*q := by rw [Nat.add_mul, Nat.mul_assoc]
  have hq' := Nat.mul_le_mul_right q hq
  rw [Nat.mul_assoc] at hq'
  have sq : r*r ≤ w*q := Nat.sqrt_le _
  have sq' : w*q ≤ r*r+r+r := Nat.sqrt_le_add _
  have a := Nat.mul_le_mul_right r (show 10*(r/10) ≤ r by omega)
  have b := Nat.mul_le_mul_right r (show r ≤ 10*(r/10)+9 by omega)
  have c := Nat.mul_le_mul_right r (show 300 ≤ r from hlarge)
  rw [Nat.mul_assoc] at a
  rw [Nat.add_mul, Nat.mul_assoc] at b
  omega

/-- Number of missing entries in the inclusive band [lo,hi]. -/
def holes (xs : List ℕ) (lo hi : ℕ) := (Finset.Icc lo hi \ xs.toFinset).card

private theorem filled {xs : List ℕ} {lo hi loss : ℕ} {test : ℕ → Bool}
    (h : holes xs lo hi ≤ loss) (ht : ∀ i, lo ≤ i → i ≤ hi → test i) :
    hi+1-lo ≤ (xs.filter test).length + loss := by
  have sub : Finset.Icc lo hi ⊆ (xs.filter test).toFinset ∪
      (Finset.Icc lo hi \ xs.toFinset) := by
    intro i hi'
    rw [Finset.mem_union, Finset.mem_sdiff, mem_toFinset, mem_toFinset, mem_filter]
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi'
    by_cases hmem : i ∈ xs
    · exact .inl ⟨hmem,ht i hl hu⟩
    · exact .inr ⟨hi',hmem⟩
  have he := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc] at he
  exact he.trans (Nat.add_le_add (toFinset_card_le _) h)

private theorem upper_density {upper : List ℕ} {d r loss : ℕ}
    (h : holes upper (d+2*r) (d+7*r) ≤ loss)
    (m : ℕ) (lo : d+3*r ≤ m) (hi : m ≤ d+6*r) :
    2*r+1 ≤ (available upper m r).card + loss := by
  have sub : Finset.Icc (m-r) (m+r) ⊆ available upper m r ∪
      (Finset.Icc (d+2*r) (d+7*r) \ upper.toFinset) := by
    intro i hi'
    rw [available, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]
    rw [Finset.mem_Icc] at hi'
    by_cases hmem : i ∈ upper.toFinset
    · exact .inl ⟨hmem,by omega⟩
    · exact .inr ⟨by omega,hmem⟩
  have he := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc] at he
  unfold holes at h
  omega

/-- Rank errors may be measured in any order, in particular on the sorted
lists even when the path cover stores old ends in a different order. -/
structure Profile (N t w q loss : ℕ) (first y second lower upper : List ℕ) : Prop where
  width : w ≤ t
  excess : 20*q ≤ w
  size : first.length = 2*w+q
  large : 300 ≤ Nat.sqrt (w*q)
  sparse : 3*loss ≤ Nat.sqrt (w*q)
  radius : w+q+7*Nat.sqrt (w*q) ≤ N
  initial : Shape N t (t+w) first y lower
  final : Shape N (t+w) (t+2*w) y second upper
  clean : (lower ++ upper).Nodup
  errors : ∃ f g z, first.Perm f ∧ y.Perm g ∧ lower.Perm z ∧
    20*(2*w+q+2*(error (t-w) f + error t g + error (2*t) z)) ≤ w*q
  lowerHoles : let d := 2*t+2*w+q; let r := Nat.sqrt (w*q)
    holes lower (d-6*r) (d-5*r) ≤ loss
  upperHoles : let d := 2*t+2*w+q; let r := Nat.sqrt (w*q)
    holes upper (d+2*r) (d+7*r) ≤ loss
  origin : 6*Nat.sqrt (w*q) ≤ 2*t+2*w+q

theorem Profile.bands {N t w q loss : ℕ} {first y second lower upper : List ℕ}
    (h : Profile N t w q loss first y second lower upper) :
    let r := Nat.sqrt (w*q)
    Bands N t (t+w) (t+2*w) (2*t+2*w+q) r (r/10) loss first y second lower upper := by
  intro r
  let d := 2*t+2*w+q
  obtain ⟨f,g,z,hf,hg,hz,he⟩ := h.errors
  have est := surplus_estimate h.width f g z (hf.length_eq.symm.trans h.size)
    (hg.length_eq.symm.trans (h.initial.xy.symm.trans h.size))
    (hz.length_eq.symm.trans (h.initial.xz.symm.trans h.size))
  have sol := surplus_range h.excess h.large he est.1 est.2
  rw [← hz.sum_eq, ← hf.sum_eq, ← hg.sum_eq] at sol
  have h₁ : 300 ≤ r := h.large
  have h₂ : 3*loss ≤ r := h.sparse
  have h₃ : w+q+7*r ≤ N := h.radius
  have h₄ : 6*r ≤ d := h.origin
  refine ⟨h.initial,h.final,h.clean,by omega,by omega, sol.1,sol.2,?_,
    upper_density h.upperHoles,by omega,by omega⟩
  have hit := filled (xs := lower) (lo := d-6*r) (hi := d-5*r)
    (test := below d r) h.lowerHoles
    (by intro i hi hu; simp only [below, decide_eq_true_eq]; omega)
  change r / 10 ≤ (lower.filter (below d r)).length
  omega

/-- Sufficient local conditions for the two matches and path extension.
The match size includes doubled positions. The omission allowance e must
also cover the deletion of all private rows. -/
theorem transition_profile {N e t w q loss : ℕ} (oracle : MatchCentered N e)
    {ps rest active : List Path} {ms : List Pairing}
    {xs ys sums marks starts D finish y lower upper : List ℕ}
    (h : Covers ps xs ys sums marks)
    (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (profile : Profile N t w q loss
      (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts ++ D)
      y (D ++ finish) lower upper)
    (target : Moment (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun p => p.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (lower ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)))
    (dense : 2*N+1+D.length ≤ 2*w+q+e)
    (few : 2*e+D.length ≤ N+1) :
    ∃ f g, Covers (update rest active ms starts D f g)
      (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun p => p.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (lower ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)) := by
  have hsize := profile.size
  have hy := profile.initial.xy.symm.trans hsize
  have hf := profile.final.xy.symm.trans hy
  have hu := profile.final.xz.symm.trans hy
  rw [length_append] at hsize hf
  exact transition_bands oracle h hp profile.bands target (by omega) (by omega)

#print axioms transition_profile
#print axioms surplus_estimate
#print axioms surplus_range

end Cut.Opening
