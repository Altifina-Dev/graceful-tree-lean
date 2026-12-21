import Cut.EndsConstantsBase

/-!
Select all remaining parameters for a smaller tree of order h at
most 300 times the number of sites k. The separator allowance is
scaled up to this same bound on h.
-/

namespace Cut.Ends
open G57 Piles ScaleHigh BalanceDepth Finset

structure Ready (k h n : ℕ) (P S : ℤ) : Prop where
  balance : Params S L h (bins H) (factor L*h) (mu S).toNat (W h)
  space : Boundary.Space n (W h) P S
  wide : 100*(W h : ℤ) < P
  high : 12*T S ≤ P
  late : 2000000000000 ≤ mu S
  block : (componentLimit k S).toNat ≤ L
  big : Heavy.need (Heavy.target Z) ≤ C
  low : Heavy.threshold Z (Boundary.limit S (W h)) ≤ K
  lo : (mu S).toNat ≤ 8*W h
  hi : 8*W h ≤ Z*h

variable {h n r k u : ℕ} {S P : ℤ}

theorem separators (chosen : Chosen k S) (size : h ≤ 300*k)
    (bound : r*((componentLimit k S).toNat+1) ≤ h) :
    (r : ℤ) ≤ 4500000*mu S := by
  obtain ⟨pos,_,_,cmp⟩ := chosen.component
  have cmp' : (r:ℤ)*(componentLimit k S+1) ≤ 300*k := by
    have := Int.ofNat_le.mpr (bound.trans size)
    push_cast at this
    rwa [Int.toNat_of_nonneg pos.le] at this
  apply le_of_mul_le_mul_right _ (show 0 < componentLimit k S + 1 by omega)
  rw [mul_assoc]
  rw [mul_assoc] at cmp
  omega

theorem closure_count {m : ℤ} (a : Large S) (le : m ≤ 5000*mu S) :
    2*(3+8*groups S+4500000*mu S+m) < 10000000*mu S ∧ 10000000*mu S < 3*S := by
  have := a.mu_min
  unfold groups
  unfold mu radix at *
  omega

private theorem separation (a : Large S) (bound : R S ≤ h)
    (upper : 2 * (Restore.Signed.ceiling (u-h) (8*W h) + S) < 4*Q0 P S) :
    2*R S < 4*W h ∧ 4*W h ≤ Q0 P S ∧ 100*(W h : ℤ) < P ∧ 12*T S ≤ P := by
  have := a.big
  have := a.boundary
  have := a.base
  have := (width h).1
  unfold Restore.Signed.ceiling Q0 at upper
  unfold Q0 T
  omega

variable {V : Type*} [Fintype V] {tree : Rooting V} {w x : V}
    {A : Finset V} {χ : V → Bool} {t weight : V → ℕ}

theorem prepare (p : Small tree w x A χ t weight C K u) (chosen : Chosen A.card S)
    (total : n = u + ∑ v ∈ A, t v) (base : P = ((n:ℤ)-1)/4) :
    Ready A.card (Fintype.card V) n P S := by
  have large := chosen.large
  have late := (Heavy.scale p.toRich heavy chosen).1
  have kh := card_le_univ A
  obtain ⟨bd,lo,hi⟩ := order chosen kh p.size
  obtain ⟨hw,zh⟩ := width (Fintype.card V)
  have pay : u+C*u ≤ n := by
    rw [total]
    exact Nat.add_le_add le_rfl p.toRich.weight
  have upper := Heavy.upper_target chosen p.pos kh p.order zh.le heavy pay base
  obtain ⟨wide,room,far,high⟩ := separation large bd upper
  have pos : 1 ≤ n := p.pos.trans ((Nat.le_add_right _ _).trans pay)
  have size := chosen.component.2.1
  have block : (componentLimit A.card S).toNat ≤ L :=
    Int.toNat_le_toNat size
  exact ⟨params large bd lo hi (late_threshold p chosen),
    ⟨pos,base,wide,room⟩,far,high,late,block,heavy,price hi (by omega),by omega,zh.le⟩

#print axioms prepare
#print axioms separators
#print axioms closure_count

end Cut.Ends
