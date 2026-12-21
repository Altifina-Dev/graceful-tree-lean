import Cut.HeavyRemainder
import Cut.HeavyBudget

/-!
Turn the payments and the covered reference positions into the
stock needed for restoration. The position equation recovers the
side and signed offset of each such parent in the smaller tree.
-/

namespace Cut.Heavy
open G57 Piles ScaleHigh Boundary Restore.Signed Hall Compress Finset

variable {V : Type*} {A H : Finset V} {t weight : V → ℕ} {S P : ℤ}
    {C K Z L I u n : ℕ} {G : Finset ℤ} {c : ℤ → ℕ}
    {f : V → Slot} {y : V → Anchor} {rs : List Payment}

theorem decode {v : V} {b : Bool} {i : ℤ}
    (a : Large S) (upper : 2 * (ceiling n I + S) < 4*Q0 P S)
    (fit : mag (y v).x ≤ I) (position : Band S (reference S b i).depth)
    (eq : old y (4*a0 S) (4*Q0 P S) v = 2*(reference S b i).label (2*P)) :
    (y v).high = b ∧ (y v).x / 4 = i := by
  have := a.base
  rw [reference_label] at eq
  unfold old Anchor.label at eq
  rw [mag,Int.natCast_natAbs,abs_le] at fit
  unfold Band reference at position
  unfold ceiling Q0 at upper
  unfold b0 Q0 at eq
  cases b <;> cases side : (y v).high <;>
    simp only [side,Bool.false_eq_true,↓reduceIte] at eq position <;>
    constructor <;> first | rfl | omega

variable [Fintype V] {T : Rooting V} {w x : V}

theorem stock {χ : V → Bool} (p : Small T w x A χ t weight C K u)
    (chosen : Chosen A.card S) (total : n = u + ∑ v ∈ A, t v)
    (base : P = ((n:ℤ)-1)/4)
    (big : need (target Z) ≤ C) (low : threshold Z L ≤ K)
    (lo : (mu S).toNat ≤ I) (hi : I ≤ Z * Fintype.card V)
    (groups : Covered S A t (target Z*u) H f G c)
    (donors : ∀ i, |i| ≤ mu S → ∀ b, ∃ v ∈ A, v ∈ H ∧ f v = reference S b i)
    (fit : ∀ z, mag (y z).x ≤ I ∧ (4 : ℤ) ∣ (y z).x)
    (inj : Function.Injective (old y (4*a0 S) (4*Q0 P S)))
    (align : ∀ v ∈ H, old y (4*a0 S) (4*Q0 P S) v = 2*(f v).label (2*P))
    (price : Charges (fun z => ∃ v ∈ A, old y (4*a0 S) (4*Q0 P S) v = z) L rs) :
    ∃ (m : ℕ) (b : Fin m → Bool) (off : Fin m → ℤ),
      ((copies A t).map (old y (4*a0 S) (4*Q0 P S))).Perm (rs.map Prod.fst ++
        univ.toList.map (fun v => Placement.parent (4*a0 S) (4*Q0 P S) (b v) (off v))) ∧
      ∃ D μ q S' d E G' c',
        Stock b off I (u-Fintype.card V) (4*Q0 P S) D μ q S' d E G' c' := by
  have enough := donor_threshold chosen p.size hi low
  have large (v : V) (hv : v ∈ A) := p.large v hv
  obtain ⟨m,b,off,split,supp,left⟩ := remainder fit inj price
    (fun v hv => (show L ≤ K by omega).trans (large v hv))
  have amount := p.toRich.weight
  have upper := upper_target chosen p.pos (card_le_univ A) p.order hi big (by omega) base
  have a := chosen.large
  have pos := a.positive
  obtain ⟨many,wide,cap,far,nonneg,span,res,few,budget⟩ := parameters a lo
  refine ⟨m,b,off,split,I,(mu S).toNat,quotient,S,firstBand S,spread S,G,c,?_,by omega,
    upper,many,lo,?_,wide,cap,far,nonneg,span,res,
    fun d hd => limits (groups.bands d hd),?_,few,budget,supp,?_,?_⟩
  · exact dvd_mul_right _ _
  · unfold ceiling
    omega
  · have cmp := enough_target p.pos p.order hi
    rw [← Nat.cast_sum]
    exact cmp.trans (Int.ofNat_le.mpr groups.room)
  · intro i hi s
    have := a.mu_min
    rw [band,mem_Icc] at hi
    have ok : |i| ≤ mu S := abs_le.mpr (by omega)
    obtain ⟨v,hv,mv,e⟩ := donors i ok s
    have eq := align v mv
    rw [e] at eq
    obtain ⟨side,offset⟩ := decode a upper (fit v).1 (a.donor s ok) eq
    have give := left v hv
    rw [side,offset] at give
    have := large v hv
    omega
  intro d hd i hi s
  obtain ⟨v,hv,mv,e,big⟩ := groups.all d hd i hi s
  have eq := align v mv
  rw [e] at eq
  have good := groups.bands d hd
  have := good.lo
  simp only [Int.natCast_natAbs] at hi
  obtain ⟨side,offset⟩ := decode a upper (fit v).1 (good.band a s (i := i) (by omega)) eq
  have give := left v hv
  rw [side,offset] at give
  have := large v hv
  omega

#print axioms stock

end Cut.Heavy
