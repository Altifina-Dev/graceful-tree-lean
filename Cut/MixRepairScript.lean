import Cut.MixRepairSupply
import Cut.MixMarkPackets

/-!
List all possible rotation tests, dropping repeated requests. A test
contains at most 24 signed translates with offsets in [-6K,6K].
The number of possible tests is polynomial in K.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh MixMark Finset
open scoped Classical
noncomputable section

def shortSets {α : Type*} [DecidableEq α] (A : Finset α) : ℕ → Finset (Finset α)
  | 0 => {∅}
  | n+1 =>
    let S := shortSets A n
    S ∪ (A ×ˢ S).image (fun p => insert p.1 p.2)

theorem shortSets_size {α : Type*} [DecidableEq α] (A : Finset α) (n : ℕ) :
    (shortSets A n).card ≤ (A.card+1)^n := by
  induction n with
  | zero => simp [shortSets]
  | succ n ih =>
    rw [shortSets]
    refine (card_union_le _ _).trans ((Nat.add_le_add_right ih _).trans ?_)
    refine (Nat.add_le_add_left (card_image_le.trans ((card_product _ _).trans_le
      (Nat.mul_le_mul_left A.card ih))) _).trans ?_
    exact le_of_eq (by ring)

theorem mem_shortSets {α : Type*} [DecidableEq α] {A C : Finset α} {n : ℕ} :
    C ∈ shortSets A n ↔ C ⊆ A ∧ C.card ≤ n := by
  induction n generalizing C with
  | zero =>
    simp [shortSets]
    rintro rfl
    exact empty_subset _
  | succ n ih =>
    rw [shortSets,mem_union,mem_image]
    constructor
    · rintro (h|⟨⟨x,S⟩,m,rfl⟩)
      · exact ⟨(ih.mp h).1,(ih.mp h).2.trans (Nat.le_succ _)⟩
      obtain ⟨hx,hs⟩ := mem_product.mp m
      obtain ⟨sub,le⟩ := ih.mp hs
      change S.card ≤ n at le
      exact ⟨insert_subset hx sub,(card_insert_le x S).trans (by omega)⟩
    · rintro ⟨sub,le⟩
      rcases C.eq_empty_or_nonempty with eq|⟨x,hx⟩
      · exact .inl (ih.mpr ⟨sub,by simp [eq]⟩)
      have bound : (C.erase x).card ≤ n := by rw [card_erase_of_mem hx]; omega
      exact .inr ⟨(x,C.erase x),mem_product.mpr ⟨sub hx,
        ih.mpr ⟨(erase_subset x C).trans sub,bound⟩⟩,insert_erase hx⟩

def slotSet (K : ℤ) := Icc (-(K/10)) (K/10)

def query (C : Finset Test) (s : ℤ) : Finset Port :=
  C.image (fun b => (b.1,b.2.1 + b.2.2*s))

def alphabet (path : Bool) (K : ℤ) : Finset Test :=
  (edges path).toFinset ×ˢ Icc (-6*K) (6*K) ×ˢ ({1,-1} : Finset ℤ)

def SafeTest (path : Bool) (K : ℤ) (b : Test) :=
  b.1 ∈ edges path ∧ (b.2.2 = 1 ∨ b.2.2 = -1) ∧
  ∀ s, Within (K/10) s → Within (6*K) (b.2.1 + b.2.2*s)

def scripts (path : Bool) (K : ℤ) :=
  (shortSets (alphabet path K) 24).filter (fun C => ∀ b ∈ C, SafeTest path K b)

variable {path : Bool} {K s : ℤ} {C : Finset Test}

theorem mem_scripts (hk : 0 ≤ K) :
    C ∈ scripts path K ↔ C.card ≤ 24 ∧ ∀ b ∈ C, SafeTest path K b := by
  rw [scripts,mem_filter,mem_shortSets]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
  intro b hb
  obtain ⟨he,sign,legal⟩ := h.2 b hb
  have fit := legal 0 (by unfold Within; omega)
  simp only [Within,mul_zero,add_zero] at fit
  exact mem_product.mpr ⟨List.mem_toFinset.mpr he,
    mem_product.mpr ⟨mem_Icc.mpr (by omega),by simpa using sign⟩⟩

theorem scripts_size (path : Bool) (hk : 1 ≤ K) :
    (scripts path K).card ≤ (200*K.toNat)^24 := by
  refine (card_filter_le _ _).trans ((shortSets_size _ _).trans (Nat.pow_le_pow_left ?_ _))
  have a := (List.toFinset_card_le _).trans (edges_le path)
  rw [alphabet,card_product,card_product,Int.card_Icc,
    show ({1,-1} : Finset ℤ).card = 2 by decide]
  have := Nat.mul_le_mul_right ((6*K+1-(-6*K)).toNat * 2) a
  omega

theorem slotSet_size (hk : 10 ≤ K) :
    K.toNat ≤ 10*(slotSet K).card ∧ (slotSet K).card ≤ K.toNat := by
  rw [slotSet,Int.card_Icc]
  omega

theorem query_size (hk : 0 ≤ K) (h : C ∈ scripts path K) (s : ℤ) :
    (query C s).card ≤ 24 := card_image_le.trans ((mem_scripts hk).mp h).1

theorem query_subset (hk : 0 ≤ K) (h : C ∈ scripts path K) (hs : s ∈ slotSet K) :
    query C s ⊆ allPorts path K := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  obtain ⟨he,_,fit⟩ := ((mem_scripts hk).mp h).2 b hb
  exact mem_allPorts.mpr ⟨he,abs_le.mpr (fit s (mem_Icc.mp hs))⟩

#print axioms scripts_size
#print axioms query_subset

end
end Cut.MixRepair
