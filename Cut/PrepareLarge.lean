import Cut.Prepare

/-!
The uniform interval hypothesis permits a denominator of at least four.
This leaves the private-mark bound feasible even when an initially
supplied denominator is small.
-/

namespace Cut.Opening
open List Exchange

theorem finite_cover_large (matchIt : IntervalPrinciple) :
    ∃ D N : ℕ, 4 ≤ D ∧ ∀ {d l B U V p k : ℕ} {Δ : ℤ}
      {x y sums marks px py pm : List ℕ} {es : List Edge} {last : Bool} {flags : List Bool},
      0 < l → 4*l-2 ≤ B → 0 < k → p = 2*k-1 → p ≤ U → (U : ℤ)-V = k-1+Δ →
      Partition U V p k x y sums marks px py pm es →
      2*(weight px py pm es + (es.map Edge.correction).sum) =
        2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) →
      Geometry B D N ⟨x,y,sums,marks⟩ last flags (squareStart d l) →
      ∃ ps : List Path, (ps.flatMap Path.xs ++ px).Perm (range U) ∧
        (ps.flatMap Path.ys ++ py).Perm (range V) ∧
        (ps.flatMap Path.sums ++ es.map Edge.payment).Perm (range (U+V-k)) ∧
        (ps.flatMap tips ++ pm).Perm (interval (U-p) p) ∧
        2*ps.length + pm.length = p ∧
        ∀ q ∈ ps, 0 < q.edges.length ∧
          q.edges.length ≤ 2*B+14+8*(directCount flags+last.toNat) := by
  obtain ⟨D,N,hD,oracle⟩ := Prepare.large_denom matchIt
  refine ⟨D,N,hD,?_⟩
  intro d l B U V p k Δ x y sums marks px py pm es last flags hl hb hk hp hu hd h eq geo
  have ht := (final_moment hk hp hu hd h).mpr eq
  obtain ⟨ps,hc,len⟩ := geo.plan.cover oracle ht (start hl hb)
  obtain ⟨hx,hy,hz,hm,hn⟩ := h.complete hc
  exact ⟨ps,hx,hy,hz,hm,hn,by simpa only [zero_add] using len⟩

#print axioms finite_cover_large

end Cut.Opening
