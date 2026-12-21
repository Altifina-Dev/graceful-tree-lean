import Cut.HeavyForms
import Cut.HeavySupply

/-!
Choose all eight positions of one group at once. The blocked
sets may include provisional lengths. An index without an earlier
neighbor can be given a fictitious neighbor at depth zero.
-/

namespace Cut.Heavy
open ScaleHigh Slice Finset

variable {S : ℤ}

private theorem trials (hg : 0 < groups S) :
    ∃ U : Finset ℤ, 320*(groups S).toNat < U.card ∧ ∀ d ∈ U, Parameter S d := by
  let f (i : ℕ) := 12*(S/12000+1+(i : ℤ))+1
  let n := 320*(groups S).toNat+1
  have inj : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  refine ⟨(range n).image f,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_range]
    exact Nat.lt_succ_self _
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  rw [mem_range] at hi
  unfold n at hi
  unfold groups at hg hi
  constructor <;> unfold f <;> omega

private theorem avoid (U : Finset ℤ) (L : Finset Slot) (f : ℤ → Index → Slot)
    (inj : ∀ i, ∀ d ∈ U, ∀ e ∈ U, f d i = f e i → d = e) :
    ∃ B : Finset ℤ, B.card ≤ 8*L.card ∧ ∀ d ∈ U, d ∉ B → ∀ i, f d i ∉ L := by
  let bad (i : Index) := U.filter fun d => f d i ∈ L
  have bound (i : Index) : (bad i).card ≤ L.card := by
    apply card_le_card_of_injOn (fun d => f d i)
    · exact fun _ h => (mem_filter.mp h).2
    exact fun _ h _ k => inj i _ (mem_filter.mp h).1 _ (mem_filter.mp k).1
  refine ⟨univ.biUnion bad,?_,?_⟩
  · have := card_biUnion_le_card_mul univ bad L.card (fun i _ => bound i)
    rwa [card_univ,card_index] at this
  exact fun _ hd out i hit =>
    out (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hd,hit⟩⟩)

theorem place (a : Large S) (hg : 0 < groups S) (L E : Finset Slot)
    (hL : (L.card : ℤ) ≤ 20 * groups S) (hE : (E.card : ℤ) ≤ 20 * groups S)
    (z : Index → Slot) (hz : ∀ i, Near S (z i)) :
    ∃ d : ℤ, Parameter S d ∧ Function.Injective (slot S d) ∧
      (∀ i, slot S d i ∉ L) ∧ Function.Injective (fun i => cost (slot S d i) (z i)) ∧
      ∀ i, cost (slot S d i) (z i) ∉ E := by
  obtain ⟨U,room,ok⟩ := trials hg
  obtain ⟨B,hB,free⟩ := avoid U L (slot S) (fun i _ _ _ _ eq => slot_at S i eq)
  obtain ⟨C,hC,clear⟩ := avoid U E (fun d i => cost (slot S d i) (z i))
    (fun i _ hd _ he => cost_at a i (hz i) (ok _ hd) (ok _ he))
  have small : (B ∪ C).card < U.card := by
    have := card_union_le B C
    omega
  obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_union,not_or] at out
  exact ⟨d,ok _ hd,slot_inj a (ok _ hd),free d hd out.1,cost_inj a (ok _ hd) z hz,
    clear d hd out.2⟩

#print axioms place

end Cut.Heavy
