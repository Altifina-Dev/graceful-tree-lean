import Cut.JoinStrips

/-!
The opening data for counting retain the number of occupied positions.
This allows the same layouts to serve a family of free passes.
-/

namespace Cut.Join

open List Exchange G57

def WideAdmits {m : ℕ} (L : ChainLengths m) (p : SkeletonShape m)
    (C D K N h k r Z : ℕ) : Prop :=
  ∃ (n₁ n₂ A B : ℕ) (u : Layout (2*k-1) N n₁ n₂ A B)
    (cs : List Link) (xs ys : List Aux) (stem aux : Paths)
    (tip : Option (Fin m) → ℕ) (short : List (Fin m)) (name : ℕ → Fin m)
    (w : Fin m → List Edge),
    3 ∣ 2*k-1 ∧ N ≤ D*k*h ∧ k*h ≤ C*(N+1-n₁-n₂) ∧ n₁+n₂ ≤ Z ∧
    Openings u (range (n₁-k)) (range (n₂-k)) L p r cs xs ys tip short name w stem aux ∧
    Conditions u L p K D h cs xs ys tip name stem aux

variable {m k n₁ n₂ N A B K D C h r Z : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {cs : List Link} {xs ys : List Aux} {L : ChainLengths m} {p : SkeletonShape m}
    {stem aux : Paths} {tip : Option (Fin m) → ℕ} {short : List (Fin m)}
    {name : ℕ → Fin m} {w : Fin m → List Edge} {o i : Used} {ps qs : List Path}

theorem Prescribed.wide_admits
    (pre : Prescribed u o i L p K D h r cs xs ys tip short name w stem aux)
    (ho : Fills u false (D*h) o ps) (hi : Fills u true (D*h) i qs)
    (hp : 3 ∣ 2*k-1) (size : N ≤ D*k*h) (free : k*h ≤ C*(N+1-n₁-n₂)) (small : n₁+n₂ ≤ Z) :
    WideAdmits L p C D K N h k r Z := by
  obtain ⟨b,he⟩ := pre.extension ho hi
  exact ⟨n₁,n₂,A,B,u,cs,_,_,stem,b,tip,short,name,w,hp,size,free,small,
    pre.openings ho hi he,pre.conditions ho hi he⟩

#print axioms Prescribed.wide_admits

end Cut.Join
