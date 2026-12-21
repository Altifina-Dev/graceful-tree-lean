import Cut.FineGraphWalk

/-!
Coloring the original graph. On each chain choose the alternating
coloring that starts on the actual side of the initial tip. The
calculation for a balanced chain makes these choices consistent at
the shared ends. Interior positions all have degree two.
-/

namespace Cut.Count

open List Join G57

variable {m : ℕ} {L : ChainLengths m} {p : SkeletonShape m} {N c r : ℕ}
    {tip : Option (Fin m) → ℕ} {w : Fin m → List Edge}

def alternatingColor (L : ChainLengths m) (tip : Option (Fin m) → ℕ) (c : ℕ) :
    L.Position → Bool
  | none => low c (tip none)
  | some ⟨i,k⟩ => alternating (low c (tip (some i))) k.val

theorem color_tip (i : Option (Fin m)) :
    alternatingColor L tip c (L.tip i) = low c (tip i) := by
  cases i <;> rfl

theorem color_step (h : Words L p N c r tip w) (bal : ∀ i, balance c (w i) = 0)
    (z : L.Slot) :
    alternatingColor L tip c (L.next p z) = !alternatingColor L tip c (some z) := by
  obtain ⟨i,k⟩ := z
  rw [ChainLengths.next]
  split
  · rfl
  · rename_i last
    have hc := (balanced_chain (h.walk i) (bal i)).1
    rw [h.size,show L.len i = k.val + 1 from le_antisymm (by omega) k.isLt] at hc
    rw [color_tip]
    exact hc.symm

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)

noncomputable def chainColor (tip : Option (Fin m) → ℕ) (c : ℕ) (x : V) :=
  alternatingColor (S.lengths e) tip c ((S.vertices e).symm x)

theorem chainColor_slot (z : (S.lengths e).Position) :
    chainColor S e tip c (S.vertices e z) = alternatingColor (S.lengths e) tip c z := by
  rw [chainColor,Equiv.symm_apply_apply]

theorem chainColor_proper (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (bal : ∀ i, balance c (w i) = 0) :
    ∀ x y, T.Adj x y → chainColor S e tip c x ≠ chainColor S e tip c y := by
  intro x y he
  obtain ⟨z,hz⟩ := (S.edges e).surjective ⟨s(x,y),T.mem_edgeSet.mpr he⟩
  have eq := (S.edges_apply e z).symm.trans (congrArg Subtype.val hz)
  have hc : chainColor S e tip c (S.vertices e (some z)) ≠
      chainColor S e tip c (S.vertices e ((S.lengths e).next (S.shape e) z)) := by
    rw [chainColor_slot,chainColor_slot,color_step h bal]
    simp
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hc
  · exact Ne.symm hc

theorem chainColor_principal {f : Label V} (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (val : ∀ z, (f (S.vertices e z)).val = h.value z) :
    ∀ x, T.degree x ≠ 2 → chainColor S e tip c x = lower f c x := by
  intro x hx
  obtain ⟨z,rfl⟩ := (S.vertices e).surjective x
  rw [chainColor_slot,lower,val]
  rcases z with _ | ⟨i,k⟩
  · rfl
  · by_cases hk : k.val = 0
    · have hk' : k = ⟨0,(S.lengths e).pos i⟩ := Fin.ext hk
      subst k
      exact (congrArg (low c) (h.tip_value (some i))).symm
    · exact (hx (S.interior_degree (e i) (Nat.pos_of_ne_zero hk) k.isLt)).elim

#print axioms chainColor_proper
#print axioms chainColor_principal

end Cut.Count
