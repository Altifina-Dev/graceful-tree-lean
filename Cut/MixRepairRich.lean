import Cut.MixRepairScript

/-!
Each test uses a given packet at most 24 times since every one of
its signed translates is injective. This also accounts for the loss
of a whole packet when just one of its entries is removed.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh Finset

def Central (path : Bool) (K : ℤ) (active : Finset Port) (n : ℕ) :=
  ∀ C ∈ scripts path K,
    1008*(6*n+3) < ((slotSet K).filter (fun s => query C s ⊆ active)).card

variable {path : Bool} {K : ℤ} {C : Finset Test} {n m : ℕ}
  {active : Finset Port} {intact : List Port}

theorem query_load (hk : 0 ≤ K) (h : C ∈ scripts path K) (T : Finset ℤ) (z : Port) :
    Dict.load T (query C) z ≤ 24 := by
  let choices (b : Test) := T.filter (fun s => (b.1,b.2.1 + b.2.2*s) = z)
  obtain ⟨le,fit⟩ := (mem_scripts hk).mp h
  have one (b : Test) (hb : b ∈ C) : (choices b).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have eq := congrArg Prod.snd ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    change b.2.1 + b.2.2*i = b.2.1 + b.2.2*j at eq
    rcases (fit _ hb).2.1 with h|h <;> rw [h] at eq <;> omega
  have size := card_biUnion_le_card_mul _ _ _ one
  rw [mul_one] at size
  refine le_trans (card_le_card ?_) (size.trans le)
  intro s hs
  obtain ⟨m,g⟩ := mem_filter.mp hs
  obtain ⟨b,hb,hit⟩ := mem_image.mp g
  exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨m,hit⟩⟩

theorem Central.rich (a : Central path K active n) (hk : 0 ≤ K) :
    Rich (6*n+3) K (edges path) (fun e x => (e,x) ∈ active) := by
  intro C le legal
  refine ⟨_,a C ((mem_scripts hk).mpr ⟨le,legal⟩),?_⟩
  intro s hs
  obtain ⟨mem,ok⟩ := mem_filter.mp hs
  exact ⟨mem_Icc.mp mem,fun b hb => ok (mem_image.mpr ⟨b,hb,rfl⟩)⟩

theorem rich_after (hk : 0 ≤ K) (a : Rich (6*n+3) K (edges path) (fun e x => (e,x) ∈ active))
    (loss : (active \ intact.toFinset).card + m ≤ n) :
    Rich (6*m+3) K (edges path) (fun e x => (e,x) ∈ intact) := by
  intro C le fit
  obtain ⟨T,sz,ok⟩ := a C le fit
  let lost := active \ intact.toFinset
  let bad (z : Port) := T.filter (fun s => z ∈ query C s)
  have size (z : Port) (_ : z ∈ lost) : (bad z).card ≤ 24 :=
    query_load hk ((mem_scripts hk).mpr ⟨le,fit⟩) T z
  have bound := card_biUnion_le_card_mul lost bad 24 size
  let U := T \ lost.biUnion bad
  have count : 1008*(6*m+3) < U.card := by
    change lost.card + m ≤ n at loss
    have := le_card_sdiff (s := lost.biUnion bad) (t := T)
    unfold U
    omega
  refine ⟨U,count,?_⟩
  intro s hs
  obtain ⟨t,out⟩ := mem_sdiff.mp hs
  refine ⟨(ok s t).1,fun b hb => List.mem_toFinset.mp ?_⟩
  by_contra no
  exact out (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨(ok s t).2 b hb,no⟩,
    mem_filter.mpr ⟨t,mem_image.mpr ⟨b,hb,rfl⟩⟩⟩)

#print axioms query_load
#print axioms Central.rich
#print axioms rich_after

end Cut.MixRepair
