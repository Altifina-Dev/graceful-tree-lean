import Cut.MixRepairProbeFacts

/-!
Conversion of simultaneous counts to the repair hypotheses.
A damaged designation and a designation already used each cost
at most one successful seed in any fixed test.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh Finset

def Abundant (path : Bool) (M K : ℤ) (whole : Finset Port) (n : ℕ) :=
  ∀ p ∈ probes path M, n < ((tests path M K p).filter (fun s => ask path M p s ⊆ whole)).card

def CanAsk (path : Bool) (M K : ℤ) (pool : List Port) (n : ℕ) :=
  ∀ p ∈ probes path M, ∀ banned : List Port, banned.length ≤ n →
    ∃ s ∈ tests path M K p, ∀ z ∈ ask path M p s, z ∈ pool ∧ z ∉ banned

variable {path : Bool} {M K : ℤ} {owner : Port → Pot} {pool intact : List Port}
  {whole : Finset Port} {n m : ℕ}

theorem Abundant.after (a : Abundant path M K whole n) (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (loss : (whole \ pool.toFinset).card + m ≤ n) : CanAsk path M K pool m := by
  intro p hp banned size
  let T := (tests path M K p).filter (fun s => ask path M p s ⊆ whole)
  let A := (whole \ pool.toFinset) ∪ banned.toFinset
  have hit (z : Port) : Dict.load T (ask path M p) z ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨ti,mi⟩ := mem_filter.mp hi
    obtain ⟨tj,mj⟩ := mem_filter.mp hj
    exact ask_injective hk hm hp (mem_filter.mp ti).1 (mem_filter.mp tj).1 mi mj
  have cap : A.card ≤ n := (card_union_le _ _).trans
    ((Nat.add_le_add_left ((List.toFinset_card_le _).trans size) _).trans loss)
  have room : A.card * 1 + (∅ : Finset ℤ).card < T.card := by
    rw [card_empty,mul_one,add_zero]
    exact cap.trans_lt (a p hp)
  obtain ⟨s,hs,_,dis⟩ := Dict.avoid hit A ∅ room
  obtain ⟨t,sub⟩ := mem_filter.mp hs
  refine ⟨s,t,fun z hz => ?_⟩
  have no := disjoint_left.mp dis hz
  exact ⟨List.mem_toFinset.mp (by
    by_contra x
    exact no (mem_union_left _ (mem_sdiff.mpr ⟨sub hz,x⟩))),
    fun hb => no (mem_union_right _ (List.mem_toFinset.mpr hb))⟩

private theorem to_list {ts ban : List Port}
    (h : ∀ z ∈ ts.toFinset, z ∈ pool ∧ z ∉ ban) :
    ts ⊆ pool ∧ ts.Disjoint ban :=
  ⟨fun _ h' => (h _ (List.mem_toFinset.mpr h')).1,
    fun _ h' => (h _ (List.mem_toFinset.mpr h')).2⟩

theorem CanAsk.start (a : CanAsk path M K pool n) (hk : 100000 ≤ K) (hm : 100*K ≤ M) :
    FirstChoices path M pool n := by
  intro v allow banned cap
  by_cases one : Initial path v
  · have tg := tag_single (by omega) allow one
    have pr : Probe.ordinary (single path M v) ∈ probes path M := mem_probes.mpr tg
    obtain ⟨s,hs,sub⟩ := a _ pr banned cap
    let z := single path M v
    have use := candidate_assets M s (mem_tags.mp tg).1
    rw [actual_single allow one] at use
    refine ⟨candidate path M z s,rest path z (origin path M z s),⟨use,rest_unique ..,?_⟩,
      to_list sub⟩
    exact fun _ m => ((suitable hk hm tg hs).2 _ m).1.2.1
  · cases v with
    | anchor x y =>
      have path' : path = true := by cases path <;> simp [Initial] at one ⊢
      subst path
      have pr : Probe.anchor x y ∈ probes true M := mem_probes.mpr ⟨rfl,allow⟩
      obtain ⟨s,hs,sub⟩ := a _ pr banned cap
      obtain ⟨lo,hi⟩ := mem_test hs
      exact ⟨_,_,internal_first hk hm allow lo hi,to_list sub⟩
    | _ => exact (one trivial).elim

theorem CanAsk.contract (a : CanAsk path M K pool n) (hk : 100000 ≤ K)
    (hm : 100*K ≤ M) : Choices path K (Good path M) pool n := by
  intro z good _ banned cap
  have tg := good.tag (by omega)
  obtain ⟨s,hs,sub⟩ := a (.ordinary z) (mem_probes.mpr tg) banned cap
  exact ⟨_,suitable hk hm tg hs,to_list sub⟩

theorem CanAsk.odd (a : CanAsk path M K pool n) (hk : 100000 ≤ K)
    (hm : 100*K ≤ M) : OddFresh path M pool n := by
  intro b e he banned cap
  obtain ⟨s,hs,sub⟩ := a (.odd e) (mem_probes.mpr ⟨b,he⟩) banned cap
  obtain ⟨lo,hi⟩ := mem_test hs
  obtain ⟨t,par⟩ := odd_trial hk hm lo hi
  exact ⟨_,t,par,sub _ (mem_singleton_self _)⟩

theorem CanAsk.pairs (a : CanAsk path M K pool n) (hk : 100000 ≤ K)
    (hm : 100*K ≤ M) : Pairs path M pool n := by
  intro e he v nz sm banned cap
  obtain ⟨s,hs,sub⟩ := a (.pair e v) (mem_probes.mpr ⟨he,nz,sm⟩) banned cap
  obtain ⟨lo,hi⟩ := mem_test hs
  rw [ask] at sub
  obtain ⟨l,u⟩ := sub _ (mem_insert_self ..)
  obtain ⟨r,w⟩ := sub _ (mem_insert_of_mem (mem_singleton_self _))
  exact ⟨_,pair_trial hk hm lo hi,l,r,u,w⟩

theorem Abundant.supply (a : Abundant path M K whole n) (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (loss : (whole \ pool.toFinset).card + m ≤ n)
    (rows : Ordinary path K (Good path M) owner pool)
    (rich : Rich (6*m+3) K (edges path) (fun e x => (e,x) ∈ intact)) :
    Supply path M K owner pool intact m := by
  have h := a.after hk hm loss
  exact ⟨rows,h.start hk hm,h.odd hk hm,h.pairs hk hm,h.contract hk hm,rich⟩

#print axioms Abundant.supply

end Cut.MixRepair
