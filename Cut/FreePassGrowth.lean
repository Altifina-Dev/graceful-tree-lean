import Cut.FreePassBudget

/-!
For each end of the joining construction, leave an arbitrary sequence
of pairs of admissible matchings in the middle. At the outer end use
the existing packet adjustment first. For both openings reserve a
constant number of passes before and after the free ones. This makes
the exact credit calculation independent of every free choice.
-/

namespace Cut.Join

open List Exchange Packets Transfers

def FreeGrowth (F V P : ℕ) : Prop :=
  ∀ {s t H M v p r R A B : ℕ} {a b j d y : ℕ → ℕ} {S : Finset (ℕ → ℕ)},
    V ≤ v → v % 2 = 1 → 3*v = p → (p-1)/2 = r →
    Plan a b s t H M j d → 0 < M → F*(s*M) ≤ p → H ≤ R*M → P ≤ A → P ≤ B →
    Inside 0 p ((range (2*t)).map y) → (∀ f ∈ S, Admissible p r f) →
    ∀ σ τ : ℕ → ℕ, ((range p).map σ).Perm (range p) → ((range p).map τ).Perm (range p) →
    ∃ d₁ d₂ : ℕ, ∀ c : Choices S (A-P), ∀ c' : Choices S (B-P),
    ∃ ps ws len, Acts p r (4*R+A) ps σ len ∧ Adjusted p (4*R+A) s t M a b j y len ∧
      Acts p r B ws τ (fun _ => 2*B) ∧ Exchange.Realizes p d₁ c ps ∧
      Exchange.Realizes p d₂ c' ws

theorem free_growth (intervals : IntervalPrinciple) :
    ∃ F V P : ℕ, FreeGrowth F V P := by
  obtain ⟨F,V,L,_,grow⟩ := packet_growth intervals
  obtain ⟨Q,U,perms⟩ := permutations_of_intervals intervals
  let D := L+Q
  let P := D+Q
  refine ⟨F,V+U,P,?_⟩
  intro s t H M v p r R A B a b j d y S hv odd hp hr plan hM small enough hA hB
    ends ok σ τ hσ hτ
  subst p r
  have perm : PermuteAt (3*v) ((3*v-1)/2) Q := perms v (by omega) odd Q le_rfl
  obtain ⟨ps,len,outer,adj⟩ := grow v (by omega) odd plan hM small enough (D := D)
    (by unfold D; omega) ends σ hσ
  obtain ⟨ws,inner⟩ := perms v (by omega) odd D (by unfold D; omega) τ hτ
  refine ⟨4*R+D,D,?_⟩
  intro c c'
  obtain ⟨ps',out,real⟩ := outer.extend_free ok c perm
  obtain ⟨ws',inn,real'⟩ := inner.extend_free ok c' perm
  have ha : 4*R+D+((A-P)+Q) = 4*R+A := by unfold P at *; omega
  have hb : D+(B-P)+Q = B := by unfold P at *; omega
  rw [Nat.add_assoc (4*R+D),ha] at out
  rw [hb] at inn
  have adjusted := adj.extend ((A-P)+Q)
  rw [ha] at adjusted
  refine ⟨ps',ws',_,out,adjusted,?_,real,real'⟩
  exact inn.congr (fun _ _ => ⟨rfl,by omega⟩)

#print axioms free_growth

end Cut.Join
