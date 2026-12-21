import Cut.RestGeometry

/-! The two lists and the cap on direct steps suffice for the outer strips. -/

namespace Cut.Join

open Opening.Prepare Schedule

variable {N A B n₁ n₂ k h b m F z g n J R T t H P : ℕ} {Δ : ℤ}
    {u : Layout (2*k-1) N n₁ n₂ A B} {s : Bool} {o : Used}

theorem scheduled_rest
    (pr : Profile (u.U s) (u.V s) (2*k-1) k b J R 0 h F z g n Δ m o.x o.y o.marks o.edges)
    (len : 4*h-2 ≤ b) (bound : 2*b+14+8*(3*h+H+3) ≤ T)
    (cost : Rest.Lengths (measured o.x o.y o.edges) (h*h) F h t k H P)
    (fund : Rest.Funding (measured o.x o.y o.edges) (h*h) F z b n P)
    (eq : 2*(Opening.weight o.x o.y o.marks o.edges +
      (o.edges.map Opening.Edge.correction).sum) = 2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1)) :
    Strips u s J R T o := by
  have sq : (first 0 h).t = h*h := by simp [first]
  rw [← sq] at fund cost
  have wide := pr.size.large
  have hl := pr.long
  have sqn : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  have pl : Rest.Plan (u.U s) (u.V s) (2*k-1) k b J R 0 h F z g n P Δ m
      o.x o.y o.marks o.edges := ⟨pr,fund,by omega⟩
  obtain ⟨flags,geom,count⟩ := pl.start cost
  let G := free (u.U s) (u.V s) (2*k-1) k o.x o.y o.marks o.edges
  refine ⟨0,h,b,Δ,G.x,G.y,G.sums,G.marks,true,flags,by omega,len,
    pr.top.total,pr.placed.partition,eq,geom,?_⟩
  change 2*b+14+8*(Opening.directCount flags+1) ≤ T
  omega

#print axioms scheduled_rest

end Cut.Join
