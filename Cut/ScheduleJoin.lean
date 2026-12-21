import Cut.ScheduleProfile
import Cut.PrepareJoin

/-!
Interface to the long-chain construction.  In an opening with a
uniform lower bound Z/2 for the width, the span bounds the number
of layers. The supplied profile deals only with the prescribed
part of the opening.
-/

namespace Cut.Join

open Opening.Prepare Schedule

variable {N A B n₁ n₂ k d l b m F z g n J R T Z H : ℕ} {Δ : ℤ}
    {u : Layout (2*k-1) N n₁ n₂ A B} {s : Bool} {o : Used}

theorem scheduled_direct
    (pr : Profile (u.U s) (u.V s) (2*k-1) k b J R d l F z g n Δ m o.x o.y o.marks o.edges)
    (len : 4*l-2 ≤ b) (bound : 2*b+14+8*H ≤ T)
    (pos : 0 < Z) (span : F ≤ (first d l).t+Z*H)
    (many : ∀ t, (first d l).t ≤ t → t ≤ F → Z ≤ 2*height (measured o.x o.y o.edges) t)
    (eq : 2*(Opening.weight o.x o.y o.marks o.edges +
      (o.edges.map Opening.Edge.correction).sum) = 2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1)) :
    Direct u s J R T o := by
  obtain ⟨js,checks,count⟩ := pr.data.checks many
  have hn := pr.size.large
  have hl := pr.long
  have square : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  change (first d l).t + Z*(js.length+1) ≤ F at count
  have total : js.length+1 ≤ H :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left (count.trans span)) pos
  exact ⟨d,l,b,m,Δ,_,js,by omega,len,pr.placed,pr.top,pr.bottom,eq,checks,by omega⟩

#print axioms scheduled_direct

end Cut.Join
