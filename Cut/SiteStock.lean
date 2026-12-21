import Cut.SiteLeaves
import Cut.RestoreGroups

/-!
Numerical conditions on the reference sites and the groups of eight.
All bounds are taken after the exterior leaves have been spent.
-/

namespace Cut.Piles

open G57 Finset List Restore.Signed
open Restore (leavesAt)
open Hall (band repeats)

structure Stock {U : Type*} [Fintype U] (hi : U → Bool) (off : U → ℤ)
    (I n : ℕ) (Q : ℤ) (D μ q : ℕ) (S b E : ℤ) (G : Finset ℤ) (c : ℤ → ℕ) : Prop where
  grid : (4 : ℤ) ∣ Q
  pos : 0 < I
  upper : 2 * (ceiling n I + S) < Q
  many : 64 ≤ μ
  small : μ ≤ D
  margin : 4 * (D : ℤ) < ceiling n I + S + 1
  wide : 4 * (μ : ℤ) ≤ S
  cap : 2 * S ≤ q * (4 * (μ : ℤ))
  far : (μ : ℤ) < b
  spread : 0 ≤ E
  span : 8 * (b + E) < S
  res : b % 3 = 1
  bounds : ∀ d ∈ G, b ≤ d ∧ d ≤ b + E ∧ d % 3 = 1
  room : ceiling n I + 1 ≤ ∑ d ∈ G, (c d : ℤ)
  few : 16 * E < (μ : ℤ) / 3
  budget : 32 * E ≤ I
  support : ∀ z, off z ∈ band D
  donor : ∀ i ∈ band μ, ∀ s, 32*q+4 + 1000000 * repeats D μ ^ 3 ≤ leavesAt hi off s i
  group : ∀ d ∈ G, ∀ i : ℤ, (i.natAbs : ℤ) = d ∨ (i.natAbs : ℤ) = 2*d →
      ∀ s, 6 * c d ≤ leavesAt hi off s i

variable {U : Type*} [Fintype U] {hi : U → Bool} {off : U → ℤ}
    {I n D μ q : ℕ} {a Q S b E : ℤ} {G : Finset ℤ} {c : ℤ → ℕ}

theorem Stock.fill (p : Stock hi off I n Q D μ q S b E G c) (a : ℤ)
    (quota : (Fintype.card U : ℤ) + n = Q - 2 * (I : ℤ) + 1)
    {rs : List Order} (valid : ∀ r ∈ rs, r.valid I) (count : nodes rs = n) :
    ∃ (L : List Edge) (ys : List Payment), Run rs L ∧
      ys.map Prod.fst = univ.toList.map (fun v => Hall.Placement.parent a Q (hi v) (off v)) ∧
      (L.map (Edge.atLabel a Q) ++ ys.map Prod.snd).Perm
        (Icc (a + I) (a + Q - I)).toList ∧
      (L.map (Edge.length a Q) ++ ys.map fee).Perm
        (Icc (I : ℤ) (Q - I)).toList := by
  obtain ⟨L,hL,_,nd,ok⟩ := from_groups a valid count p.grid p.pos p.upper p.many p.small
    p.margin p.wide p.cap p.far p.spread p.span p.res p.bounds p.room p.few p.budget
    p.support p.donor p.group quota
  obtain ⟨ys,e,x,y⟩ := leaf_rows nd ok
  exact ⟨L,ys,hL,e,x,y⟩

end Cut.Piles
