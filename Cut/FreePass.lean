import Cut.FreePassJoin
import Cut.FreePassRecover
import Cut.WideInputs

/-!
Turning the two openings into a family of graceful labelings.

The construction fixes the opening data, including the cut and all
principal labels. Each free pass uses two independent admissible
matchings. Their recovery uses only unordered edges. The fixed number
P of passes reserved at each end includes the preliminary permutations
used when applying the packet transfer theorem.
-/

namespace Cut.Join

open List Exchange G57

theorem wide_family (intervals : IntervalPrinciple) (C D : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ K₀ k₀ h₀ P : ℕ,
    ∀ {m K N h k r Z : ℕ} {L : ChainLengths m} {p : SkeletonShape m},
    L.order = N+1 → K₀ ≤ K → k₀ ≤ k → h₀ ≤ h → 2*r < k →
    WideAdmits L p C D K N h k r Z →
    ∀ S : Finset (ℕ → ℕ), (∀ f ∈ S, Admissible (2*k-1) (k-1) f) →
    (∀ f ∈ S, ∀ g ∈ S, (∀ i < 2*k-1, f i = g i) → f = g) →
    ∃ t R : ℕ, 128*R ≤ h+128 ∧ N+1 ≤ Z + (2*k-1)*(8*R+4*P+2*t) ∧
      (2*k-1)*(8*R+4*P+2*t) ≤ N+1 ∧ WordFamily L p N r (S.card^(2*t)) := by
  obtain ⟨F,V,P,grow⟩ := free_growth intervals
  refine ⟨threshold F C D,3*V+2,128*C*(P+8)+1,P,?_⟩
  intro m K N h k r Z L p order hK hk hh hr had S ok sep
  obtain ⟨n₁,n₂,A,B,u,cs,xs,ys,stem,aux,tip,short,name,w,hp,size,free,small,op,hc⟩ := had
  have fit := op.fit order hc hC hD (by omega) hp size free
  have raw := op.raw order Perm.rfl Perm.rfl hr hc
  obtain ⟨v,R,A',B',alloc,hR⟩ := allocate_bounded fit hK (V := V) (P := P)
    (by omega) (by omega)
  have he := alloc.pass_count
  refine ⟨(A'-P)+(B'-P),R,hR,by omega,by omega,?_⟩
  obtain ⟨d₁,d₂,join⟩ := raw.free_join fit alloc grow hK (by omega) ok
  have hs := alloc.size
  rw [alloc.width] at hs
  have op' := op.repartition hs
  refine family_of_recorded (u.repartition hs) ok sep (tip := tip)
    (d := d₁) (d' := d₂) ?_
  intro c c'
  obtain ⟨ss,qs,j,d,mate,len,ps,ws,complete,outer,inner⟩ := join c c'
  obtain ⟨out,hout,seen,seen'⟩ := complete.with_edges Perm.rfl op'
  exact ⟨out,hout,recorded_of_paths complete.joined.outer.toCover outer seen,
    recorded_of_paths complete.joined.inner.toCover inner seen'⟩

#print axioms wide_family

end Cut.Join
