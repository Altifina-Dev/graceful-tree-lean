import Cut.MixRepairSystem

/-!
For any given label or length, each column has at most two
displacements using that resource. This bounds both the prescribed
load and the number of ways an unprescribed entry can hit a resource.
-/

namespace Cut.MixRepair
open Rotation MixMark Finset

def possible (M : ℤ) (e : Edge) : Resource → Finset ℤ
  | .inl x =>
    if e = anchorEdge then {x-centerA M,x-centerB M}
    else if e = leafEdge then {centerX M-x}
    else {x-centerX M,x-centerY M}
  | .inr d =>
    if e = anchorEdge then {d-centerA M}
    else {d-signedCenter M e,-d-signedCenter M e}

def places (path : Bool) (M : ℤ) (r : Resource) :=
  (edges path).toFinset.biUnion fun e => (possible M e r).image (Prod.mk e)

variable {path : Bool} {M K s : ℤ} {z : Port} {e : Edge} {r : Resource}

theorem places_card (path : Bool) (M : ℤ) (r : Resource) : (places path M r).card ≤ 12 := by
  refine le_trans (card_biUnion_le_card_mul _ _ 2 ?_) ?_
  · intro e _
    refine card_image_le.trans ?_
    cases r <;> simp only [possible] <;> split <;> try split
    all_goals first | exact (card_insert_le _ _).trans (by simp) | simp
  · have := (List.toFinset_card_le _).trans (edges_le path)
    omega

theorem mem_places (he : z.1 ∈ edges path) (hr : r ∈ claim path (actual path M z)) :
    z ∈ places path M r := by
  obtain ⟨e,x⟩ := z
  refine mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,mem_image.mpr ⟨x,?_,rfl⟩⟩
  cases path <;> simp [edges,three,six] at he <;>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> cases r <;>
      simp [possible,anchorEdge,leafEdge,actual,decode,claim,abs_eq_max_neg] at hr ⊢ <;> omega

theorem target_bound (path : Bool) (M K : ℤ) (r : Resource) :
    Dict.load (tags path M) (system path M K).target r ≤ 12 := by
  refine le_trans (card_le_card ?_) (places_card path M r)
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact mem_places (mem_tags.mp a).1 b

set_option maxHeartbeats 600000 in
/-- Each companion column varies along the line of seeds. -/
theorem origin_injective (a : z.1 ∈ edges path) (he : e ∈ edges path) (ne : e ≠ z.1) (M : ℤ) :
    Function.Injective (fun s => read e (origin path M z s)) := by
  obtain ⟨d,x⟩ := z
  cases path <;> simp [edges,three,six] at a he <;>
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> try exact (ne rfl).elim
  all_goals
    intro i j eq
    simp [origin,offset,Rotation.read,col,anchorEdge,leafEdge,xEdge,yEdge,middle,last] at eq
    omega

theorem request_injective (a : z.1 ∈ edges path) {v : Port} {i j : ℤ}
    (hi : v ∈ requests path M z i) (hj : v ∈ requests path M z j) : i = j := by
  obtain ⟨mi,ne⟩ := mem_rest.mp (List.mem_toFinset.mp hi)
  have he := (mem_ports.mp mi).1
  have one := (mem_ports.mp mi).2
  have two := (mem_ports.mp (mem_rest.mp (List.mem_toFinset.mp hj)).1).2
  have neq : v.1 ≠ z.1 := by
    intro eq
    apply ne
    exact Prod.ext eq (one.symm.trans (eq ▸ (mem_ports.mp (origin_through M i a)).2))
  exact origin_injective a he neq M (one.trans two.symm)

#print axioms request_injective
#print axioms target_bound

end Cut.MixRepair
