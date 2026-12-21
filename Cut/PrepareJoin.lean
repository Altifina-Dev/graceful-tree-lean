import Cut.PrepareFree
import Cut.JoinStrips

/-!
Numerical input to the joining argument for an opening in which all
steps are direct. This applies to the inner opening. Free lists and
the geometric choices during the construction are derived.
-/

namespace Cut.Join
open List Opening.Prepare

variable {k n₁ n₂ N A B J R T : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B} {s : Bool} {o : Used}

def Direct (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) (J R T : ℕ) (o : Used) : Prop :=
  ∃ (d l b m : ℕ) (Δ : ℤ) (last : Cutoff) (js : List Cutoff),
    2 ≤ l ∧ 4*l-2 ≤ b ∧ Placed (u.U s) (u.V s) (2*k-1) k o.x o.y o.marks o.edges ∧
    Opening.Prepare.Top (u.U s) (u.V s) (2*k-1) k Δ last m o.x o.y o.marks o.edges ∧
    Bottom (u.U s) (u.V s) k d l o.x o.y o.edges ∧
    2*(Opening.weight o.x o.y o.marks o.edges + (o.edges.map Opening.Edge.correction).sum) =
      2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) ∧
    Checks b J R (u.U s) (u.V s) k o.x o.y o.edges last js (first d l) ∧
    2*b+14+8*(js.length+1) ≤ T

theorem Direct.strips (h : Direct u s J R T o) : Strips u s J R T o := by
  obtain ⟨d,l,b,m,Δ,last,js,hl,hb,placed,top,bot,eq,checks,len⟩ := h
  let G := free (u.U s) (u.V s) (2*k-1) k o.x o.y o.marks o.edges
  refine ⟨d,l,b,Δ,G.x,G.y,G.sums,G.marks,true,js.map (fun _ => true),by omega,hb,
    top.total,placed.partition,eq,placed.geometry hl top bot checks,?_⟩
  rw [all_direct]
  exact len

theorem direct_fills (intervals : Exchange.IntervalPrinciple) :
    ∃ J R : ℕ, 4 ≤ J ∧ ∀ {k n₁ n₂ N A B T : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
      {s : Bool} {o : Used}, Direct u s J R T o → ∃ ps, Fills u s T o ps := by
  obtain ⟨J,R,hJ,fill⟩ := cover_strips intervals
  exact ⟨J,R,hJ,fun h => fill h.strips⟩

#print axioms Direct.strips
#print axioms direct_fills

end Cut.Join
