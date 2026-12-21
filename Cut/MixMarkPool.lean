import Cut.MixMarkTickets
import Cut.MixMarkStore

/-!
Here the tags prescribe entries, while the seeds specify the
remaining potentials. Even before computing the probabilities,
the dictionary supplies compatible ordinary rows. Packets form
a separate family of mutually disjoint batches.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {A S J : Type*} {path : Bool} {P : Dict.Data A S Resource}
    {D : A → Finset S} {k d u : ℕ}

theorem packet_bound (path : Bool) (q : J → List Row)
    (len : ∀ i, (q i).length ≤ 12)
    (sep : ∀ i j, i ≠ j → Disjoint (useAll path (inventory path (q i)))
      (useAll path (inventory path (q j)))) :
    Bounded 84 (fun i => useAll path (inventory path (q i))) := by
  constructor
  · intro i
    exact (use_count path _).trans (Nat.mul_le_mul_right _ (len i))
  intro r
  by_cases h : ∃ i, r ∈ useAll path (inventory path (q i))
  · obtain ⟨i,hi⟩ := h
    refine ⟨{i},by simp,fun j hj => mem_singleton.mpr ?_⟩
    exact Classical.byContradiction fun ne => disjoint_left.mp (sep j i ne) hj hi
  exact ⟨∅,by simp,fun i hi => (h ⟨i,hi⟩).elim⟩

structure Pool (path : Bool) (P : Dict.Data A S Resource)
    (D : A → Finset S) (J : Type*) (u : ℕ) where
  ordinary : Ticket P D → Row
  link : ∀ i, useAll path ((ordinary i).assets path) = roster P D i
  small : Bounded (7+u) (roster P D)
  packet : J → List Row
  len : ∀ i, (packet i).length ≤ 12
  sep : ∀ i j, i ≠ j → Disjoint (useAll path (inventory path (packet i)))
    (useAll path (inventory path (packet j)))

namespace Pool
variable (p : Pool path P D J u)

def bindRows := Sum.elim (fun i => [p.ordinary i]) p.packet

theorem single (i : Ticket P D) :
    useAll path (inventory path (p.bindRows (.inl i))) = roster P D i := by
  simpa [bindRows,inventory] using p.link i

def store : Store path (Ticket P D ⊕ J) (7+u+84) where
  rows := p.bindRows
  size := by
    rintro (i|j)
    · exact (show 1 ≤ 12 by decide)
    exact p.len j
  incidence := by
    have e : (fun i => useAll path (inventory path (p.bindRows i))) =
        Sum.elim (roster P D) (fun j => useAll path (inventory path (p.packet j))) := by
      funext i
      cases i with
      | inl i => exact p.single i
      | inr j => rfl
    rw [e]
    exact p.small.either (packet_bound path p.packet p.len p.sep)

end Pool

end
end Cut.MixMark
