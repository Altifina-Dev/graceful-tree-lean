import Cut.PortRequests

/-! Complete the small terminals with the packets still intact. -/

namespace Cut.Fibers
open List Tiles

variable {s h : ℕ} {K : ℤ} {term : Fin 3 → List ℤ} {damaged : Fin 3 → Finset ℤ}
    {intact : List Row}

/-- All three terminal lists are absorbed exactly. Only the two companions
per terminal need to be clear and undamaged. Terminal values may be repeated
and may themselves be damaged. -/
theorem terminal (hs : 2 ≤ s) (hk : 10^10 ≤ K) (small : 10000000*(s : ℤ) ≤ K)
    (hd : ∀ c, ((damaged c).card : ℤ) ≤ K/1000000)
    (len : ∀ c, (term c).length = s) (bounds : ∀ c, ∀ x ∈ term c, |x| ≤ K)
    (total : (term 0).sum + (term 1).sum + (term 2).sum = 0)
    (width : 6*K < (h : ℤ)) (balanced : ∀ a ∈ intact, a.Balanced)
    (packets : ∀ c x, |x| ≤ 6*K → Clear x → x ∉ damaged c → packet h c x ∈ intact) :
    ∃ T : List Row, (∀ a ∈ T, a.Balanced) ∧
      ∀ c, (term c ++ intact.map (col c)).Perm (T.map (col c)) := by
  obtain ⟨L,req,rows,cols,size,nd,eq,avail⟩ := terminal_requests hk small hd len bounds total
  have cap (c) : ((damaged c).card : ℤ) ≤ K/10000 := by have := hd c; omega
  obtain ⟨U,good,perm⟩ := triangle_release (s := 2*s) (by omega) hk (by omega) cap
    size nd eq avail width balanced packets
  refine ⟨L ++ U, fun a ha => (mem_append.mp ha).elim (rows a) (good a), ?_⟩
  intro c
  rw [map_append]
  exact ((perm c).append_left _).trans ((Perm.of_eq (append_assoc ..).symm).trans
    ((cols c).symm.append_right _))

#print axioms terminal

end Cut.Fibers
