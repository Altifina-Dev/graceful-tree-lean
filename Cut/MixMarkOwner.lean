import Cut.MixMarkSplit

/-!
Each accepted ordinary row has one designated port. Two accepted
rows cannot share it, since their prescribed claims would intersect.
This gives the owner function used during the exact repair.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset Rotation
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r)) (x : p.State c)

def tickets := univ.filter (fun t : p.OrdinaryIndex =>
  p.pool.store.book.taken c (.inl t) x)

def ticket (t : p.OrdinaryIndex) := t.1.val

def whole := (p.tickets c x).image p.ticket

def chosen := univ.filter (fun z : ↥(allPorts path K) => p.pool.ready c z x)

def active := (p.chosen c x).image Subtype.val

theorem mem_whole (z : MixRepair.Port) : z ∈ p.whole c x ↔ p.pool.has c z x := by
  simp [whole,tickets,Pool.has,ticket,and_comm]

theorem mem_active (z : MixRepair.Port) : z ∈ p.active c x ↔
    ∃ h : z ∈ allPorts path K, p.pool.ready c ⟨z,h⟩ x := by
  simp [active,chosen]

theorem simple : Set.InjOn p.ticket (p.tickets c x : Set p.OrdinaryIndex) := by
  intro i hi j hj eq
  by_contra ne
  have far := p.pool.store.book.distinct c (mem_filter.mp hi).2 (mem_filter.mp hj).2
    (fun e => ne (Sum.inl.inj e))
  have a : Disjoint (roster (system path M K) p.seeds i)
      (roster (system path M K) p.seeds j) := by
    rw [← p.pool.single i,← p.pool.single j]
    exact far
  obtain ⟨v,hv⟩ := claim_nonempty path (actual path M (p.ticket i))
  have b : v ∈ (system path M K).target j.1.val := by rw [eq] at hv; exact hv
  exact Finset.disjoint_left.mp a (p.lib.covers _ i.1.property _ i.2.property hv)
    (p.lib.covers _ j.1.property _ j.2.property b)

def potential (t : p.OrdinaryIndex) := origin path M (p.ticket t) t.2.val

theorem assigned : ∃ f : MixRepair.Port → Pot,
    (∀ i ∈ p.tickets c x, f (p.ticket i) = p.potential i) ∧
    Ordinary path K (Good path M) f (p.whole c x).toList := by
  let f (z : MixRepair.Port) : Pot :=
    if h : z ∈ p.whole c x then p.potential (mem_image.mp h).choose else 0
  have eq (i) (hi : i ∈ p.tickets c x) : f (p.ticket i) = p.potential i := by
    have h : p.ticket i ∈ p.whole c x := mem_image_of_mem _ hi
    unfold f
    rw [dif_pos h]
    exact congrArg p.potential (p.simple c x (mem_image.mp h).choose_spec.1 hi
      (mem_image.mp h).choose_spec.2)
  refine ⟨f,eq,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_toList.mp hz)
  rw [eq i hi]
  have hk := p.scale.size
  have hm := p.scale.small
  exact suitable hk (by omega) i.1.property (p.lib.sub _ i.1.property i.2.property)

#print axioms assigned

end
end Cut.MixMark.Library
