import Cut.SiteConclusion

/-!
Numerical leaves use integer coordinates during construction. Once
the two lists are complete, the label list guarantees nonnegativity
both at new leaves and at their prescribed parents.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List Twin Restore.Signed
open scoped Classical

variable {V : Type*} [Fintype V] {n : ℕ}

abbrev Payment := ℤ × ℤ
def fee (r : Payment) := mag (r.2 - r.1)
def line (n : ℕ) := (List.range n).map (fun i : ℕ => (i : ℤ))

theorem line_pos {i : ℤ} (h : i ∈ line n) : 0 ≤ i := by
  rw [line,List.mem_map] at h
  obtain ⟨j,_,hj⟩ := h
  omega

theorem line_nat (n : ℕ) : (line n).map Int.toNat = List.range n := by
  rw [line,List.map_map]
  simp only [Function.comp_def,Int.toNat_natCast]
  exact List.map_id _

def natural (r : Payment) : Row := ⟨r.1.toNat,r.2.toNat⟩

theorem nat_cost {x y : ℤ} (a : 0 ≤ x) (b : 0 ≤ y) :
    Nat.dist x.toNat y.toNat = (mag (x-y)).toNat := by
  unfold Nat.dist mag
  omega

theorem pay_integer {R : Rooting V} {S : Finset V} {t : V → ℕ}
    (f : V → ℤ) (rs : List Payment)
    (asks : (rs.map Prod.fst).Perm ((copies S t).map f))
    (labels : (univ.toList.map f ++ rs.map Prod.snd).Perm (line n))
    (values : (univ.toList.map (Compress.cost R f) ++ rs.map fee).Perm (line n)) :
    Paid R S t n := by
  have pos (v : V) : 0 ≤ f v :=
    line_pos (labels.mem_iff.mp (mem_append_left _ (List.mem_map.mpr ⟨v,by simp,rfl⟩)))
  have pays (z : Payment) (hz : z ∈ rs) :
      (natural z).pay = (fee z).toNat := by
    obtain ⟨v,_,he⟩ := List.mem_map.mp (asks.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))
    have a : 0 ≤ z.1 := he ▸ pos v
    have b : 0 ≤ z.2 :=
      line_pos (labels.mem_iff.mp (mem_append_right _ (List.mem_map.mpr ⟨z,hz,rfl⟩)))
    exact (Nat.dist_comm _ _).trans (nat_cost b a)
  refine ⟨Int.toNat ∘ f,rs.map natural,?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,natural] using asks.map Int.toNat
  · simpa only [List.map_map,Function.comp_def,natural,List.map_append,line_nat] using
      labels.map Int.toNat
  have eq := values.map Int.toNat
  rw [List.map_append,line_nat,List.map_map,List.map_map] at eq
  have cost : dist R (Int.toNat ∘ f) = Int.toNat ∘ Compress.cost R f :=
    funext fun v => nat_cost (pos v) (pos _)
  rw [List.map_map,cost,List.map_congr_left (f := Row.pay ∘ natural) (g := Int.toNat ∘ fee) pays]
  exact eq

end Cut.Piles
