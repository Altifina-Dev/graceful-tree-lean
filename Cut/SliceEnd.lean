import Cut.SliceGather
import Cut.SliceFees
import Cut.HeavyStock

/-!
The initial placement fixes all parents needed at the two ends.
The frame supplies the other positions, including all contacts
with the initial placement. Together their two lists leave precisely
the intervals for restoration.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh Piles
open scoped Classical

universe u

theorem place : Piles.Place.{u} Ends.C Ends.K := by
  intro V _ R w x A χ t weight u n p size
  let P := ((n : ℤ)-1)/4
  obtain ⟨S,ss,rows,chosen,pl⟩ := ScaleHigh.supply (Ends.large_sites p)
  have r := Ends.prepare (P := P) p chosen size rfl
  have path : Path R w x χ := ⟨p.first,p.second,p.apart,p.proper⟩
  obtain ⟨H,f,tag,G,c,q,old,split,small,fixed,groups⟩ := gather p path chosen r pl
  obtain ⟨ys,ds,ts,g,y,free,pc,fill,hit,att,int⟩ :=
    q.layout path old split pl chosen small r.balance
  have par := q.parents p.start pl fixed tag P y hit
  obtain ⟨rs,charge,lab,len⟩ := Boundary.numerical pl fill att r.space int par
    (labels_pay P S f H y) (values_pay q path chosen.large r.high old tag g y pc)
  have lab' := lab
  rw [List.append_assoc] at lab'
  have inj := injective_of_labels lab'
  have range : InteriorRange S (Ends.W (Fintype.card V)) y := int.range
  have fit := q.fit chosen.large r.space.wide range
  have plain := q.plain chosen.large p.start range
  obtain ⟨m,hi,off,split',stock⟩ := Heavy.stock (y := points S f H y) p chosen size
    r.space.endpoint r.big r.low r.lo r.hi groups fixed.donors fit inj
    (fun _ hv => at_old P S f y hv) charge
  exact ⟨8*Ends.W (Fintype.card V),4*a0 S,4*Q0 P S,points S f H y,rs,m,hi,off,
    fit,plain,inj,split',lab,len,stock⟩

#print axioms place

end Cut.Slice
