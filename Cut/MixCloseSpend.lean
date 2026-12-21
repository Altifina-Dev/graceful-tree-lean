import Cut.MixCloseOfferList
import Cut.MixCloseMiddleList
import Cut.MixCloseLongValid

/-!
Count new exclusions by set difference. Using an end label for a
long edge in a leaf window costs nothing on the middle lists.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def Rise {α : Type*} [DecidableEq α] (A B : Finset α) (n : ℕ) := (B \ A).card ≤ n

namespace Rise
variable {α : Type*} [DecidableEq α] {A B C : Finset α} {n m : ℕ}

theorem refl (A : Finset α) (n : ℕ) : Rise A A n := by simp [Rise]

theorem of_cover (cover : B ⊆ A ∪ C) (size : C.card ≤ n) : Rise A B n := by
  refine le_trans (card_le_card ?_) size
  intro x hx
  obtain ⟨hb,no⟩ := mem_sdiff.mp hx
  exact (mem_union.mp (cover hb)).resolve_left no

theorem trans (a : Rise A B n) (b : Rise B C m) : Rise A C (n+m) := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add a b))
  intro x hx
  obtain ⟨hc,no⟩ := mem_sdiff.mp hx
  by_cases h : x ∈ B
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,no⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨hc,h⟩)

theorem mono (a : Rise A B n) (le : n ≤ m) : Rise A B m := le_trans a le

theorem card (a : Rise A B n) : B.card ≤ A.card+n := by
  have := le_card_sdiff A B
  unfold Rise at a
  omega

theorem subset (a : Rise A B n) {U V : Finset α} (sub : V \ U ⊆ B \ A) : Rise U V n :=
  le_trans (card_le_card sub) a

theorem restrict (a : Rise A B n) (P : α → Prop) [DecidablePred P] :
    Rise (A.filter P) (B.filter P) n := by
  apply a.subset
  intro x hx
  obtain ⟨m,no⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun h => no (mem_filter.mpr ⟨h,(mem_filter.mp m).2⟩)⟩

theorem restrict_inter (a : Rise A B n) (t : Finset α) : Rise (A ∩ t) (B ∩ t) n := by
  apply a.subset
  intro x hx
  obtain ⟨m,no⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨(mem_inter.mp m).1,fun h => no (mem_inter.mpr ⟨h,(mem_inter.mp m).2⟩)⟩

end Rise

def centerHit (M : ℕ) : Asset → Prop
  | .label x => midRange M x
  | .length d => 5*d ≤ 4*(M:ℤ)
  | _ => False

def stripHit (M j : ℕ) : Asset → Prop
  | .label x => x < j ∨ (M:ℤ)-j < x
  | .length _ => True
  | _ => False

def lowHead (path : Bool) (j : ℕ) : Asset → Prop
  | .anchor x _ => path = false ∧ x < j
  | _ => False

variable {T : Tree}

def Board.midSpent (B : Board T) (M : ℕ) (marked : Finset Asset) :=
  (B.spent marked).filter (centerHit M)

def Board.endSpent (B : Board T) (M j : ℕ) (marked : Finset Asset) :=
  (B.spent marked).filter (stripHit M j)

def absentHeads (B : Board T) (path : Bool) (W : Finset (Window T))
    (j : ℕ) (marked : Finset Asset) :=
  (marked \ anchors B path W).filter (lowHead path j)

def blocked (B : Board T) (path : Bool) (W : Finset (Window T))
    (M j : ℕ) (marked : Finset Asset) :=
  B.endSpent M j marked ∪ absentHeads B path W j marked

variable {B C : Board T} {x : T.V} {z : ℤ} {M k : ℕ} {marked : Finset Asset}

theorem Board.put_cost (hx : x ∉ B.P) (z : ℤ) (small : (B.neighbors x).card ≤ k) :
    Rise B.used (B.put x z).used (k+1) := by
  let L := (B.neighbors x).image (fun y => Asset.length (distance z y))
  have cap : (insert (Asset.label z) L).card ≤ k+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans small) _)
  apply Rise.of_cover _ cap
  intro v hv
  simp only [used,put_labels hx,put_paid hx,image_insert,image_union,image_image,
    mem_union,mem_insert,L,Function.comp_def] at hv ⊢
  tauto

theorem Board.keep_middle (hx : x ∉ B.P) (lo : ¬ midRange M z)
    (hi : ∀ y ∈ B.neighbors x, 4*(M:ℤ) < 5*distance z y) (marked : Finset Asset) :
    (B.put x z).midSpent M marked ⊆ B.midSpent M marked := by
  intro v m
  obtain ⟨a,c⟩ := mem_filter.mp m
  obtain ⟨u,t⟩ := mem_inter.mp a
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_,t⟩,c⟩
  rw [used,put_labels hx,put_paid hx,image_insert,image_union,mem_union,mem_insert,mem_union] at u
  rcases u with (rfl|u)|(u|u)
  · exact (lo c).elim
  · exact mem_union_left _ u
  · exact mem_union_right _ u
  obtain ⟨d,hd,rfl⟩ := mem_image.mp u
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
  exact ((hi y hy).not_ge c).elim

#print axioms Board.put_cost
#print axioms Board.keep_middle

end
end Cut.MixClose
