import Cut.FinePassJoin
import Cut.FreePassRecover
import Cut.FinePassWords

/-!
Preserving the exceptional edges throughout a family of labelings.
The packet plan pairs opposite signs and the chain construction
retains these signs on the actual edges. All free passes remain
independent, as in FreePass.
-/

namespace Cut.Join

open List Exchange G57

section

variable {m p A B N j r d t n₁ n₂ : ℕ} {L : ChainLengths m} {shape : SkeletonShape m}
    {tip : Option (Fin m) → ℕ} {S : Finset (ℕ → ℕ)}

theorem fine_of_recorded (u : Layout p N n₁ n₂ A B)
    (ok : ∀ f ∈ S, Admissible p j f)
    (sep : ∀ f ∈ S, ∀ g ∈ S, (∀ i < p, f i = g i) → f = g)
    {d' t' : ℕ}
    (produce : ∀ c : Choices S t, ∀ c' : Choices S t', ∃ w, FineWords L shape N u.cut r tip w ∧
      Recorded ((finRange m).flatMap w) p A d u.outX u.outY c ∧
      Recorded ((finRange m).flatMap w) p B d' u.inY u.inX c') :
    FineFamily L shape N r (S.card ^ (2*(t+t'))) := by
  classical
  have hc : Fintype.card (Choices S t × Choices S t') = S.card ^ (2*(t+t')) := by
    rw [Fintype.card_prod]
    simp only [Choices,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
    rw [pow_mul,pow_add]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let out := fun i => produce (e i).1 (e i).2
  let w := fun i => Classical.choose (out i)
  have spec (i) := Classical.choose_spec (out i)
  refine ⟨u.cut,tip,w,fun i => (spec i).1,?_⟩
  intro i i' hi
  apply e.injective
  exact Prod.ext
    ((spec i).2.1.recover (spec i').2.1 ok sep ((spec i').1.1.detect_outer u) hi)
    ((spec i).2.2.recover (spec i').2.2 ok sep ((spec i').1.1.detect_inner u) hi)

#print axioms fine_of_recorded

end

theorem fine_family (intervals : IntervalPrinciple) (C D : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ K₀ k₀ h₀ P : ℕ,
    ∀ {m K N h k r Z : ℕ} {L : ChainLengths m} {p : SkeletonShape m},
    L.order = N+1 → K₀ ≤ K → k₀ ≤ k → h₀ ≤ h → 2*r < k →
    FineAdmits L p C D K N h k r Z →
    ∀ S : Finset (ℕ → ℕ), (∀ f ∈ S, Admissible (2*k-1) (k-1) f) →
    (∀ f ∈ S, ∀ g ∈ S, (∀ i < 2*k-1, f i = g i) → f = g) →
    ∃ t R : ℕ, 128*R ≤ h+128 ∧ N+1 ≤ Z + (2*k-1)*(8*R+4*P+2*t) ∧
      (2*k-1)*(8*R+4*P+2*t) ≤ N+1 ∧ FineFamily L p N r (S.card^(2*t)) := by
  obtain ⟨F,V,P,grow⟩ := free_growth intervals
  refine ⟨threshold F C D,3*V+2,128*C*(P+8)+1,P,?_⟩
  intro m K N h k r Z L p order hK hk hh hr had S ok sep
  obtain ⟨n₁,n₂,A,B,u,cs,xs,ys,stem,aux,tip,short,name,w,hp,size,free,small,op,hc,fine⟩ := had
  have fit := op.fit order hc hC hD (by omega) hp size free
  have raw := op.raw order Perm.rfl Perm.rfl hr hc
  obtain ⟨v,R,A',B',alloc,hR⟩ := allocate_bounded fit hK (V := V) (P := P)
    (by omega) (by omega)
  have he := alloc.pass_count
  refine ⟨(A'-P)+(B'-P),R,hR,by omega,by omega,?_⟩
  have signs := fine.signed op.forest raw.inner
  obtain ⟨d₁,d₂,join⟩ := raw.fine_join fit alloc grow hK (by omega) (signs.credited _) ok
  have hs := alloc.size
  rw [alloc.width] at hs
  have op' := op.repartition hs
  have cut : (u.repartition hs).cut = u.cut := by
    rw [Layout.cut,Layout.repartition_width]
    rfl
  refine fine_of_recorded (u.repartition hs) ok sep (tip := tip)
    (d := d₁) (d' := d₂) ?_
  intro c c'
  obtain ⟨ss,qs,j,d,mate,len,ps,ws,complete,good,outer,inner⟩ := join c c'
  obtain ⟨out,hout,seen,seen'⟩ := complete.with_fine Perm.rfl op'
    (by rw [cut]; exact fine) (by rw [cut]; exact hc.crossing)
    (by rw [cut]; exact hc.outPaths) (by rw [cut]; exact signs) (by rw [cut]; exact good)
  exact ⟨out,hout,recorded_of_paths complete.joined.outer.toCover outer seen,
    recorded_of_paths complete.joined.inner.toCover inner seen'⟩

#print axioms fine_family

end Cut.Join
