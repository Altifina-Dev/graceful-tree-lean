import Cut.JoinFill
import Cut.JoinReduction
import Cut.PrepareLarge

/-!
Interface to the construction of the two openings. After specifying
the short chains and the fixed paths, the remaining hypotheses concern
only the strip geometry and the integer parameters of the openings.
-/

namespace Cut.Join

open List Exchange G57

universe u

variable {m k n₁ n₂ N A B K D C h r J R T : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {cs : List Link} {xs ys : List Aux} {L : ChainLengths m} {p : SkeletonShape m}
    {stem aux : Paths} {tip : Option (Fin m) → ℕ} {short : List (Fin m)}
    {name : ℕ → Fin m} {w : Fin m → List Edge} {o i : Used} {ps qs : List Path}

theorem Prescribed.admits
    (pre : Prescribed u o i L p K D h r cs xs ys tip short name w stem aux)
    (ho : Fills u false (D*h) o ps) (hi : Fills u true (D*h) i qs)
    (hp : 3 ∣ 2*k-1) (size : N ≤ D*k*h) (free : k*h ≤ C*(N+1-n₁-n₂)) :
    Admits L p C D K N h k r := by
  obtain ⟨b,he⟩ := pre.extension ho hi
  exact ⟨n₁,n₂,A,B,u,cs,_,_,stem,b,tip,short,name,w,hp,size,free,
    pre.openings ho hi he,pre.conditions ho hi he⟩

/-- Input on one side of the opening. The target T bounds the length
of every auxiliary path. J and R come from the finite strip lemma. -/
def Strips (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) (J R T : ℕ) (o : Used) : Prop :=
  ∃ (d l b : ℕ) (Δ : ℤ) (x y sums marks : List ℕ) (last : Bool) (flags : List Bool),
    0 < l ∧ 4*l-2 ≤ b ∧ (u.U s : ℤ) - u.V s = k-1+Δ ∧
    Opening.Partition (u.U s) (u.V s) (2*k-1) k x y sums marks o.x o.y o.marks o.edges ∧
    2*(Opening.weight o.x o.y o.marks o.edges + (o.edges.map Opening.Edge.correction).sum) =
      2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) ∧
    Opening.Geometry b J R ⟨x,y,sums,marks⟩ last flags (Opening.squareStart d l) ∧
    2*b+14+8*(Opening.directCount flags+last.toNat) ≤ T

theorem cover_strips (intervals : IntervalPrinciple) :
    ∃ J R : ℕ, 4 ≤ J ∧ ∀ {k n₁ n₂ N A B T : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
      {s : Bool} {o : Used}, Strips u s J R T o → ∃ ps, Fills u s T o ps := by
  obtain ⟨J,R,hJ,cover⟩ := Opening.finite_cover_large intervals
  refine ⟨J,R,hJ,?_⟩
  intro k n₁ n₂ N A B T u s o strips
  obtain ⟨d,l,b,Δ,x,y,sums,marks,last,flags,hl,hb,hd,part,eq,geo,upper⟩ := strips
  obtain ⟨ps,hx,hy,hp,hm,_,len⟩ := cover hl hb (by have := u.positive; omega) rfl
    (u.enough s) hd part eq geo
  exact ⟨ps,hx,hy,hp,hm,fun q hq => ⟨(len q hq).1,(len q hq).2.trans upper⟩⟩

def LayoutData {m : ℕ} (L : ChainLengths m) (p : SkeletonShape m)
    (J R C D K N h k r : ℕ) : Prop :=
  ∃ (n₁ n₂ A B : ℕ) (u : Layout (2*k-1) N n₁ n₂ A B) (o i : Used)
    (cs : List Link) (xs ys : List Aux) (stem aux : Paths)
    (tip : Option (Fin m) → ℕ) (short : List (Fin m)) (name : ℕ → Fin m)
    (w : Fin m → List Edge),
    3 ∣ 2*k-1 ∧ N ≤ D*k*h ∧ k*h ≤ C*(N+1-n₁-n₂) ∧
    Prescribed u o i L p K D h r cs xs ys tip short name w stem aux ∧
    Strips u false J R (D*h) o ∧ Strips u true J R (D*h) i

def Prescribe : Prop :=
  ∀ J R : ℕ, 4 ≤ J → ∃ C D K₀ : ℕ, 0 < C ∧ 0 < D ∧ ∀ K, K₀ ≤ K → ∃ B H : ℕ, 0 < B ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
    ∀ (S : TreeSkeleton T) {m : ℕ} (e : Fin m ≃ S.chains.Chain),
      T.IsTree → 3 ≤ m → ∀ h, H ≤ h → Scale.Fits (10^7) B m (Fintype.card V - 1) h →
      ∃ k r : ℕ, k ≤ 20 * (h+B*m) ∧ r*h ≤ k ∧ (k ≤ 128*h → r = 0) ∧
        LayoutData (S.lengths e) (S.shape e) J R C D K (Fintype.card V - 1) h k r

theorem build_of_strips (intervals : IntervalPrinciple) (prescribe : Prescribe.{u}) :
    Build.{u} := by
  obtain ⟨J,R,hJ,fill⟩ := cover_strips intervals
  obtain ⟨C,D,K₀,hC,hD,build⟩ := prescribe J R hJ
  refine ⟨C,D,K₀,hC,hD,?_⟩
  intro K hK
  obtain ⟨B,H,hB,run⟩ := build K hK
  refine ⟨B,H,hB,?_⟩
  intro V _ T _ S m e ht hm h hh fit
  obtain ⟨k,r,hk,hr,hz,n₁,n₂,a,b,u,o,i,cs,xs,ys,stem,aux,tip,short,name,w,hp,size,
    free,pre,outer,inner⟩ := run T S e ht hm h (by omega) fit
  obtain ⟨ps,ho⟩ := fill outer
  obtain ⟨qs,hi⟩ := fill inner
  exact ⟨k,r,hk,hr,hz,pre.admits ho hi hp size free⟩

theorem long_of_strips (intervals : IntervalPrinciple) (prescribe : Prescribe.{u}) :
    LongChains.{u} :=
  long_of_openings intervals (build_of_strips intervals prescribe)

#print axioms Prescribed.admits
#print axioms cover_strips
#print axioms build_of_strips
#print axioms long_of_strips

end Cut.Join
