import Cut.MixRepairInternal

/-!
Each test asks for at most five compatible designations. Each has
a linear number of seeds, and each designation occurs for at most
one seed of a fixed test.
-/

namespace Cut.MixRepair
open Rotation MixMark Finset
open scoped Classical

variable {path : Bool} {M K s i j : ℤ} {p : Probe} {z : Port} {e : Edge}

theorem mem_test (h : s ∈ tests path M K p) : 1 ≤ s ∧ 1000*s ≤ K := by
  cases p <;> simp [tests,seeds] at h <;> omega

theorem tests_count (hk : 100000 ≤ K) (hp : p ∈ probes path M) :
    K.toNat ≤ 2000*(tests path M K p).card := by
  have a := mem_probes.mp hp
  cases p with
  | ordinary z => exact seeds_count hk a
  | anchor u b =>
    have sz := (internal_exceptions M u b).count (Icc 1 (K/1000))
    rw [Int.card_Icc] at sz
    rw [tests]
    omega
  | _ =>
    change K.toNat ≤ 2000*(Icc 1 (K/1000)).card
    rw [Int.card_Icc]
    omega

theorem ask_size (hp : p ∈ probes path M) (s : ℤ) : (ask path M p s).card ≤ 5 := by
  cases p with
  | ordinary z =>
    have m : z ∈ tags path M := mem_probes.mp hp
    exact (List.toFinset_card_le _).trans (rest_size (origin_through M s (mem_tags.mp m).1))
  | anchor a b => exact (List.toFinset_card_le _).trans le_rfl
  | pair e v => exact (card_insert_le _ _).trans (by simp)
  | odd e => simp [ask]

theorem pair_trial (hk : 100000 ≤ K) (hm : 100*K ≤ M) (lo : 1 ≤ s) (hi : 1000*s ≤ K) :
    Trial M (pairValue M s) := by
  unfold Trial pairValue
  omega

theorem odd_trial (hk : 100000 ≤ K) (hm : 100*K ≤ M) (lo : 1 ≤ s) (hi : 1000*s ≤ K) :
    Trial M (oddValue M s) ∧ oddValue M s%2 ≠ gap M%2 := by
  unfold Trial oddValue
  omega

theorem ask_good (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (hp : p ∈ probes path M) (hs : s ∈ tests path M K p) (hz : z ∈ ask path M p s) :
    Good path M z := by
  have h : 10000 ≤ M := by omega
  have a := mem_probes.mp hp
  obtain ⟨lo,hi⟩ := mem_test hs
  cases p with
  | ordinary u => exact ((suitable hk hm a hs).2 z (List.mem_toFinset.mp hz)).1
  | anchor a' b =>
    obtain ⟨rfl,allow⟩ := a
    exact internal_good hk hm allow lo hi (List.mem_toFinset.mp hz)
  | pair e v =>
    obtain ⟨he,nz,sm⟩ := a
    have r := pair_trial hk hm lo hi
    rw [ask,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (r.short h).good h he
    · exact (r.partner h sm nz).1.good h he
  | odd e =>
    obtain ⟨_,he⟩ := a
    rw [ask,mem_singleton] at hz
    subst z
    exact ((odd_trial hk hm lo hi).1.short h).good h he

theorem ask_tags (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (hp : p ∈ probes path M) (hs : s ∈ tests path M K p) :
    ask path M p s ⊆ tags path M :=
  fun _ hz => (ask_good hk hm hp hs hz).tag (by omega)

theorem ask_compatible (hk : 100000 ≤ K) (hm : 100*K ≤ M)
    (hp : p ∈ probes path M) (hs : s ∈ tests path M K p) :
    Dict.Compatible (ask path M p s) (system path M K).target := by
  have h := mem_probes.mp hp
  obtain ⟨lo,hi⟩ := mem_test hs
  cases p with
  | ordinary z =>
    change z ∈ tags path M at h
    change s ∈ seeds path M K z at hs
    have a := (mem_seeds.mp hs).2.2.separate.perm (candidate_assets M s (mem_tags.mp h).1)
    exact Separate.compatible a.tail
  | anchor a b =>
    obtain ⟨rfl,_⟩ := h
    rw [tests] at hs
    exact (internal_separate (mem_filter.mp hs).2 M).compatible
  | pair e v =>
    obtain ⟨he,nz,sm⟩ := h
    have ne := ((pair_trial hk hm lo hi).partner (by omega) sm nz).2.2
    have sep : Separate path
        ([Signed M e (pairValue M s),Signed M e (v-pairValue M s)].map (actual path M)) := by
      simp [Separate,actual_signed he,claim,ne]
    simpa [ask] using sep.compatible (K := K)
  | odd e =>
    intro i hi j hj ne
    rw [ask,mem_singleton] at hi hj
    exact (ne (hi.trans hj.symm)).elim

theorem ask_injective (hk : 100000 ≤ K) (hm : 100*K ≤ M) (hp : p ∈ probes path M)
    (ti : i ∈ tests path M K p) (tj : j ∈ tests path M K p)
    (hi : z ∈ ask path M p i) (hj : z ∈ ask path M p j) : i = j := by
  have a := mem_probes.mp hp
  cases p with
  | ordinary u =>
    change u ∈ tags path M at a
    exact request_injective (mem_tags.mp a).1 hi hj
  | anchor a b => exact internal_injective (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  | pair e v =>
    obtain ⟨_,_,sm⟩ := a
    obtain ⟨li,ui⟩ := mem_test ti
    obtain ⟨lj,uj⟩ := mem_test tj
    simp [ask,Signed,pairValue] at hi hj
    rw [abs_eq_max_neg] at sm
    rcases hi with rfl|rfl <;> simp at hj <;> omega
  | odd e =>
    rw [ask,mem_singleton] at hi hj
    have := congrArg Prod.snd (hi.symm.trans hj)
    simp only [Signed,oddValue] at this
    omega

#print axioms tests_count
#print axioms ask_tags
#print axioms ask_compatible
#print axioms ask_injective

end Cut.MixRepair
