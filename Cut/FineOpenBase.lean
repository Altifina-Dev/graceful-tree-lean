import Cut.WideInputs

/-!
The refined opening data keep track of the exceptional edges in the
inner auxiliary paths. Their lengths are consecutive and the two
sides of the cut have the same number of exceptions.
-/

namespace Cut.Join

open List Exchange G57

structure Fine (c r : ℕ) (ys : List Aux) (aux : Paths) : Prop where
  few : ∀ y ∈ ys, ((piece aux (true,y)).filter (missed c)).length ≤ 1
  lengths : (((ys.flatMap fun y => piece aux (true,y)).filter (missed c)).map gap).Perm
    ((range r).map Nat.succ)
  balanced : ((((ys.flatMap fun y => piece aux (true,y)).filter (missed c)).map
    fun e => if e.1 ≤ c then (1:ℤ) else -1).sum) = 0
  matching : (((ys.flatMap fun y => piece aux (true,y)).filter (missed c)).flatMap
    fun e => [e.1,e.2]).Nodup

def FineAdmits {m : ℕ} (L : ChainLengths m) (p : SkeletonShape m)
    (C D K N h k r Z : ℕ) : Prop :=
  ∃ (n₁ n₂ A B : ℕ) (u : Layout (2*k-1) N n₁ n₂ A B)
    (cs : List Link) (xs ys : List Aux) (stem aux : Paths)
    (tip : Option (Fin m) → ℕ) (short : List (Fin m)) (name : ℕ → Fin m)
    (w : Fin m → List Edge),
    3 ∣ 2*k-1 ∧ N ≤ D*k*h ∧ k*h ≤ C*(N+1-n₁-n₂) ∧ n₁+n₂ ≤ Z ∧
    Openings u (range (n₁-k)) (range (n₂-k)) L p r cs xs ys tip short name w stem aux ∧
    Conditions u L p K D h cs xs ys tip name stem aux ∧
    Fine u.cut r ys aux

end Cut.Join
