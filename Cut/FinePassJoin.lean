import Cut.FreePassGrowth
import Cut.FinePassPrepare
import Cut.Joining

/-!
Use the free joining construction after grouping rows by sign.
The balance of every packet is retained when the meetings are chosen.
-/

namespace Cut.Join

open List Exchange Packets Transfers

private theorem inner_perm {p k : ℕ} (hk : 0 < k) (hp : p = 2 * k - 1) :
    ((range p).map (reverseIndex p ∘ shift (k-1))).Perm (range p) := by
  have h := shift_perm (k-1)
  rw [show width (k-1) = p by unfold width; omega] at h
  rw [← map_map]
  exact (h.map _).trans (reverse_perm p)


theorem Raw.fine_join {F V P C D K N h k n₁ n₂ v R A B : ℕ}
    {cs : List Link} {xs ys : List Aux} {S : Finset (ℕ → ℕ)}
    (raw : Raw k K D N h n₁ n₂ cs xs ys)
    (fit : Fit C D K N h k cs.length n₁ n₂)
    (alloc : Allocation F V P C D N h k cs.length n₁ n₂ v R A B)
    (grow : FreeGrowth F V P) (hK : threshold F C D ≤ K) (hh : 0 < h)
    {w : Aux → ℤ} (signs : Signed w (ys.map (Aux.add (2*B+1))))
    (ok : ∀ f ∈ S, Admissible (2*k-1) (k-1) f) :
    ∃ d₁ d₂ : ℕ, ∀ c : Choices S (A-P), ∀ c' : Choices S (B-P),
    ∃ ss qs j d mate len ps ws,
      Complete k K D N h n₁ n₂ (4*R+A) B (weight D*h) (reserve C D)
        (range (n₁-k)) (range (n₂-k)) cs xs ys ss qs j d mate len ps ws ∧
        (∀ q ∈ qs, neutral w q) ∧
        Exchange.Realizes (2*k-1) d₁ c ps ∧ Exchange.Realizes (2*k-1) d₂ c' ws := by
  have inv := raw.credited alloc
  have he : weight D ≤ K := by
    have := Nat.le_mul_of_pos_left (weight D) (show 0 < 2*(reserve C D+1)+1 by omega)
    unfold threshold at hK
    omega
  obtain ⟨ss,qs,prep,good⟩ := neutral_prepare inv hh he (by rw [length_map]; exact alloc.sparse)
    signs
  obtain ⟨needs,pos,bound,bal⟩ := prep.indexed
  have hw : 0 < weight D := by unfold weight; omega
  have hm : 0 < reserve C D := Nat.mul_pos (Nat.mul_pos (by decide) fit.positive) hw
  obtain ⟨j,d,plan⟩ := distribute (Nat.mul_pos hw hh)
    (fun i hi => target_bound hK (needs i hi)) pos bound bal
  obtain ⟨mate,hp,paired⟩ := mate_exists inv prep plan
  have hs := alloc.room
  have ht := alloc.size
  rw [alloc.width] at hs ht
  have hk := fit.width
  have plan' := plan
  rw [length_map] at plan'
  obtain ⟨d₁,d₂,run⟩ := grow alloc.large alloc.odd alloc.width (r := k-1) (by omega)
    plan' hm hs alloc.enough alloc.outer alloc.inner (prep.named inv) ok mate _ hp
    (inner_perm (by omega) rfl)
  refine ⟨d₁,d₂,?_⟩
  intro c c'
  obtain ⟨ps,ws,len,outer,adj,inner,real,real'⟩ := run c c'
  refine ⟨ss,qs,j,d,mate,len,ps,ws,⟨prep,plan',?_,?_,paired,?_,?_⟩,good,real,real'⟩
  · exact (all_projections prep plan false).trans inv.outer
  · exact (all_projections prep plan true).trans inv.inner
  · exact joined_of_acts (by omega) rfl fit.outer fit.inner ht Perm.rfl Perm.rfl outer inner
  · intro i hi
    rw [← length_map (Link.add (4*R+A) B) (as := cs)] at hi adj
    exact exact_connection inv prep plan adj hi

#print axioms Raw.fine_join

end Cut.Join
