import Cut.MixOpenCoverage

/-!
The initial seven vertices are only needed when X=2. Thereafter
each right depth is either an ordinary supplied vertex or one of
the replacements. Both pay the same planned deficit.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

def firsts (X : ℕ) : Finset ℕ := if X = 2 then {0,1,3} else ∅

def lead (X : ℕ) : Finset (ℕ × ℕ) :=
  if X = 2 then {(3,2),(3,0),(0,0),(0,1),(1,1),(1,3)} else ∅

def special (L X S : ℕ) := if X = 2 then indices L S else ∅

def ordinary (L X S : ℕ) := depths X S \ (special L X S).image (spur L)

def supply (X : ℕ) (u : ℕ → ℕ) (y : ℕ) := X + u (y-2*X)

def before (L X : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  (bill L X u i,spur L (back i))

def patch (L : ℕ) (f : ℕ → ℕ) (h : ℕ) := (left L h (f h),spur L (f h))

def paid (L X S : ℕ) (u f : ℕ → ℕ) :=
  lead X ∪ (ordinary L X S).image (fun y => (supply X u y,y)) ∪
  (special L X S).image (before L X u) ∪ (gaps X S u).image (patch L f)

def extras (L X S : ℕ) (u f : ℕ → ℕ) :=
  firsts X ∪ (special L X S).image (bill L X u) ∪
    (gaps X S u).image (fun h => left L h (f h))

variable {L X S D i : ℕ} {u f : ℕ → ℕ}

theorem special_sub : special L X S ⊆ indices L S := by
  unfold special
  split
  · exact Subset.rfl
  exact empty_subset _

theorem lead_facts (x : X = 0 ∨ X = 2) :
    (range X ⊆ firsts X) ∧ (firsts X).card ≤ 3 ∧ firsts X ⊆ range 4 ∧
    lead X ⊆ firsts X ×ˢ range 4 ∧
    (lead X).image (fun e => e.1+e.2) = range (3*X) ∧
    (lead X).card = 3*X := by
  rcases x with rfl|rfl <;> decide

theorem Scale.origin_cases (s : Scale L X S D u) : X = 0 ∨ X = 2 := by
  have := s.start
  have := s.origin
  omega

theorem Scale.special_depth (s : Scale L X S D u) (h : i ∈ special L X S) :
    spur L i ∈ depths X S := by
  have := s.head (special_sub h)
  exact mem_Ico.mpr (by omega)

theorem Scale.lead_unique (s : Scale L X S D u) :
    Set.InjOn (fun e => e.1+e.2) (lead X : Set (ℕ × ℕ)) := by
  obtain ⟨_,_,_,_,h,k⟩ := lead_facts s.origin_cases
  exact card_image_iff.mp (by rw [h,card_range,k])

theorem Scale.read_before (s : Scale L X S D u) (hi : i ∈ special L X S) :
    (before L X u i).1+(before L X u i).2 = plan X u (spur L i) := (s.read (special_sub hi)).2

theorem Choices.read {h : ℕ} (a : Choices L X S (gaps X S u) f) (g : h ∈ gaps X S u) :
    (patch L f h).1+(patch L f h).2 = h := by
  have := (a.good h g).early
  unfold patch left
  dsimp only
  omega

theorem Scale.paid_size (s : Scale L X S D u) (f : ℕ → ℕ) :
    (paid L X S u f).card ≤ S + X + (gaps X S u).card := by
  let R := special L X S
  let O := ordinary L X S
  let Y := O.image (fun y => (supply X u y,y))
  let Z := R.image (before L X u)
  have sub : R.image (spur L) ⊆ depths X S :=
    image_subset_iff.mpr fun _ h => s.special_depth h
  have large := s.big
  have split : O.card = S-2*X-R.card := by
    rw [show O = depths X S \ R.image (spur L) from rfl,card_sdiff_of_subset sub,
      card_image_of_injective _ (spur_strict (by omega : 16 ≤ L)).injective,
      depths,Nat.card_Ico]
  have low := card_le_card sub
  rw [card_image_of_injective _ (spur_strict (by omega : 16 ≤ L)).injective,
    depths,Nat.card_Ico] at low
  have := s.room
  have := s.start
  have := (lead_facts s.origin_cases).2.2.2.2.2
  have := card_union_le (lead X) Y
  have := card_union_le (lead X ∪ Y) Z
  have : Y.card ≤ O.card := card_image_le
  have : Z.card ≤ R.card := card_image_le
  exact (card_union_le _ _).trans (Nat.add_le_add (show (lead X ∪ Y ∪ Z).card ≤ S+X
    by omega) card_image_le)

#print axioms Scale.paid_size

end Cut.MixOpen
