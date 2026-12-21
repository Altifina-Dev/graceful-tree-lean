import Cut.MixCloseLongList

/-!
Only the short outside lengths of a path require marks. Each asset
has at most two inverse images, even when both preimages lie in a
single list.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def preimages (M : ℕ) (i : LongCase) : Asset → Finset ℤ
  | .anchor a _ => {a}
  | .label y => {y,y+i.1-M}
  | .length r => {i.2.1-r,i.2.2+r+i.1-M}

theorem long_load (path : Bool) (M : ℕ) (i : LongCase) (v : Asset) :
    Dict.load (longList path M i) (longAsk path M i) v ≤ 2 := by
  have cap : (preimages M i v).card ≤ 2 := by
    cases v <;> simp only [preimages] <;> first | exact (card_insert_le _ _).trans (by simp) | simp
  refine le_trans (card_le_card ?_) cap
  intro x hx
  have := (mem_filter.mp hx).2
  cases path <;> cases v <;> simp [longAsk,preimages,far] at this ⊢ <;> omega

variable {M j : ℕ} {a b x : ℤ} {path : Bool} {i : LongCase}

theorem long_compatible (m : i ∈ longCases path M) (h : x ∈ longList path M i) :
    Dict.Compatible (longAsk path M i x) (MixMark.claim path) := by
  intro u hu v hv ne
  have small := (ends_bound m h).small
  have large := (ends_bound m h).large
  cases path
  · simp [longAsk] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      simp [MixMark.claim,disjoint_left] at ne ⊢ <;> omega
  · simp [longAsk] at hu hv
    rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
      simp [MixMark.claim] at ne ⊢ <;> omega

theorem long_allowed (m : i ∈ longCases path M) (h : x ∈ longList path M i) :
    ∀ v ∈ longAsk path M i x, v.Allowed path M ∧ Initial path v := by
  obtain ⟨_,_,p⟩ := mem_longCases.mp m
  obtain ⟨lo,_,_,cap,sm,lg,_⟩ := ends_bound m h
  cases path <;> simp [longAsk,Asset.Allowed,Initial] at p ⊢ <;> omega

theorem long_size (path : Bool) (M : ℕ) (i : LongCase) (x : ℤ) :
    (longAsk path M i x).card ≤ 4 := by
  cases path
  · exact (card_insert_le _ _).trans (by simp)
  have four {a b c d : Asset} : ({a,b,c,d} : Finset Asset).card ≤ 4 := by
    have := card_insert_le a ({b,c,d} : Finset Asset)
    have := card_insert_le b ({c,d} : Finset Asset)
    have := card_insert_le c ({d} : Finset Asset)
    have := card_singleton d
    omega
  exact four

theorem long_valid (m : i ∈ longCases path M) :
    ValidList path M 4 (longList path M i) (longAsk path M i) :=
  ⟨fun v => (long_load path M i v).trans (by decide),fun _ h =>
    ⟨long_size ..,long_compatible m h,long_allowed m h⟩⟩

#print axioms long_valid

end
end Cut.MixClose
