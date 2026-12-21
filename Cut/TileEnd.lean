import Cut.TileEndScale
import Cut.PortLeftover
import Cut.Burn

/-! The integer interval principle from a single supply of rows.
The same list supplies contractions for large terminals and central
packets for the terminal release. -/

namespace Cut.Fibers
open Tiles

theorem conclude (initial : ∀ m : ℤ, Large m → ∃ L : List Row, Distinct L ∧
    (∀ a ∈ L, a.Balanced ∧ ∀ c, |col c a| ≤ m) ∧
    2*m+1 ≤ (L.length : ℤ)+8000*R ∧ Spares m L ∧
    ∀ c t, |t| ≤ 6*(m/500) → Clear t → packet (clearHeight m) c t ∈ L) :
    Exchange.IntervalPrinciple := by
  obtain ⟨D,N,pos,scale⟩ := end_scale Burn.factor Burn.factor_pos
  refine ⟨D,N,pos,?_⟩
  intro r hr
  obtain ⟨big,large,cap,room⟩ := scale r hr
  obtain ⟨L,distinct,valid,dense,spares,packets⟩ := initial r big
  apply centered_of_rows
  intro target input
  obtain ⟨alive,blocked,term,p,cost,cover,sizes⟩ := start_scale input large cap
    distinct (fun a ha => (valid a ha).2) dense
  have bound (c) (x) (hx : x ∈ target c) : |x| ≤ (r : ℤ) :=
    abs_le.mpr ((input.centered c).2 x hx)
  obtain ⟨small,done,intact,burned,s,split,loss,balanced,coverage,
    hs,le,len,_,shrink,total⟩ := Burn.contract (by omega) spares (fun a ha => (valid a ha).1)
      p cost cover sizes (fun c => (input.centered c).1) bound input.length input.total room
  obtain ⟨hk,sz,damage⟩ := terminal_scale big room le loss
  exact terminal_after hs hk sz len shrink total (clear_scale big).2.1 damage split packets
    balanced coverage

#print axioms conclude

end Cut.Fibers
