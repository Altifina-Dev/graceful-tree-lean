import Cut.MixCloseArcs

/-!
Insert one label and pay its earlier neighbors. The descriptions of
the two enlarged images also keep track of future exclusions.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen Finset
open scoped Classical
noncomputable section

def distance (z y : ℤ) := |z-y|

namespace Board
variable {T : Tree} {B : Board T} {x : T.V} {z : ℤ} {X S M : ℕ}

def put (B : Board T) (x : T.V) (z : ℤ) : Board T :=
  ⟨insert x B.P,fun v => if v = x then z else B.p v⟩

def neighbors (B : Board T) (x : T.V) := (near T.R B.P x).image B.p

theorem put_extends (hx : x ∉ B.P) (z : ℤ) : (B.put x z).Extends B :=
  ⟨subset_insert _ _,fun _ hv => if_neg (by rintro rfl; contradiction)⟩

theorem put_value (B : Board T) (x : T.V) (z : ℤ) : (B.put x z).p x = z := if_pos rfl

theorem put_labels (hx : x ∉ B.P) (z : ℤ) :
    (B.put x z).labels = insert z B.labels := by
  have eq := put_extends hx z
  change (insert x B.P).image (B.put x z).p = _
  rw [image_insert,put_value,image_congr (show ∀ v ∈ B.P, (B.put x z).p v = B.p v from
    fun _ m => eq.2 m)]
  rfl

theorem put_paid (hx : x ∉ B.P) (z : ℤ) :
    (B.put x z).paid = B.paid ∪ (B.neighbors x).image (distance z) := by
  have eq := put_extends hx z
  change (arcs T.R (insert x B.P)).image (fee T (B.put x z).p) = _
  rw [arcs_insert hx,image_union,image_congr (show ∀ v ∈ arcs T.R B.P,
    fee T (B.put x z).p v = fee T B.p v from fun _ m => old_fee eq.2 m)]
  congr 1
  rw [neighbors,image_image,image_image]
  apply image_congr
  intro v hv
  obtain ⟨m,e⟩ := mem_near.mp hv
  rw [Function.comp_apply,fee_child e,put_value,eq.2 m]
  rfl

theorem Sound.neighbor_count (h : B.Sound X S M) (x : T.V) :
    (B.neighbors x).card = (near T.R B.P x).card :=
  card_image_of_injOn (fun _ a _ b => h.1.labels (mem_near.mp a).1 (mem_near.mp b).1)

theorem Sound.put (h : B.Sound X S M) (hx : x ∉ B.P) (lo : 0 ≤ z) (hi : z ≤ M)
    (fresh : z ∉ B.labels)
    (free : ∀ y ∈ B.neighbors x, distance z y ∉ B.paid)
    (unique : Set.InjOn (distance z) (B.neighbors x)) :
    (B.put x z).Sound X S M := by
  have ext := put_extends hx z
  have shift := h.1.shift
  refine ⟨⟨empty_subset _,shift,?_,?_,?_,fun i a b => ext.labels (h.1.lower i a b),
    fun i a b => ext.labels (h.1.upper i a b),fun i a b => ext.paid (h.1.covers i a b)⟩,
    ext.labels h.2⟩
  · apply card_image_iff.mp
    change (B.put x z).labels.card = (insert x B.P).card
    rw [put_labels hx,card_insert_of_notMem fresh,card_insert_of_notMem hx,labels,
      card_image_of_injOn h.1.labels]
  · have dis : Disjoint B.paid ((B.neighbors x).image (distance z)) := by
      refine disjoint_right.mpr ?_
      intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact free y hy
    apply card_image_iff.mp
    change (B.put x z).paid.card = (arcs T.R (insert x B.P)).card
    rw [put_paid hx,card_union_of_disjoint dis,card_image_of_injOn unique,h.neighbor_count,
      arcs_count hx,paid,card_image_of_injOn h.1.lengths]
  · intro y hy
    rcases mem_insert.mp hy with rfl|a
    · rw [put_value]
      omega
    rw [ext.2 a]
    exact h.1.range _ a

end Board

#print axioms Board.Sound.put

end
end Cut.MixClose
