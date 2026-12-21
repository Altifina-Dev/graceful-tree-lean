import Cut.MixOpenParity
import Cut.MixOpenPathSites
import Mathlib.Data.List.Sort

/-!
Request the supplier groups in increasing label order. Charge a
jump in label to every earlier complete group, each of which has
at least m entries.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Order {V : Type*} (B : Finset V) (w : V → ℤ) (f : ℕ → V) : Prop where
  onto : (range B.card).image f = B
  inj : Set.InjOn f (range B.card)
  sorted : ∀ i j, i ≤ j → j < B.card → w (f i) ≤ w (f j)

variable {V : Type*} {B : Finset V} {w : V → ℤ} {f : ℕ → V}

theorem Order.mem (a : Order B w f) {i : ℕ} (h : i < B.card) : f i ∈ B := by
  exact a.onto ▸ mem_image_of_mem f (mem_range.mpr h)

theorem Order.earlier (a : Order B w f) (i : ℕ) :
    (B.filter (fun v => w v < w (f i))).card ≤ i := by
  have sub : B.filter (fun v => w v < w (f i)) ⊆ (range i).image f := by
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    rw [← a.onto] at m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    have low : j < i := by
      by_contra! no
      exact e.not_ge (a.sorted i j no (mem_range.mp hj))
    exact mem_image_of_mem _ (mem_range.mpr low)
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

theorem ordered (B : Finset V) (w : V → ℤ) (z : V) :
    ∃ f, Order B w f := by
  let le (x y : V) := decide (w x ≤ w y)
  let xs := B.toList.mergeSort le
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Int.le_trans
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Int.le_total _ _
  have perm : xs.Perm B.toList := List.mergeSort_perm _ _
  have ord : xs.Pairwise (fun i j => w i ≤ w j) := by
    simpa only [le,decide_eq_true_eq] using List.sorted_mergeSort tr total B.toList
  have len : xs.length = B.card := perm.length_eq.trans B.length_toList
  let f (i : ℕ) := if h : i < xs.length then xs[i] else z
  have onto : (range B.card).image f = B := by
    ext x
    rw [mem_image,← mem_toList,← perm.mem_iff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have low := mem_range.mp hi
      have g : i < xs.length := by omega
      exact (show f i = xs[i] from dif_pos g).symm ▸ List.getElem_mem g
    intro m
    obtain ⟨i,g,e⟩ := List.mem_iff_getElem.mp m
    exact ⟨i,mem_range.mpr (by omega),(dif_pos g).trans e⟩
  refine ⟨f,onto,card_image_iff.mp (by rw [onto,card_range]),?_⟩
  intro i j h low
  rcases h.eq_or_lt with rfl|e
  · exact le_rfl
  have a : i < xs.length := by omega
  have b : j < xs.length := by omega
  rw [show f i = xs[i] from dif_pos a,show f j = xs[j] from dif_pos b]
  exact List.pairwise_iff_getElem.mp ord i j a b e

structure Stock (T : Tree) (A B : Finset T.V) (L m : ℕ) (p : T.V → ℤ) : Prop where
  group : ∀ v ∈ B, T.R.parent v ∈ A
  many : ∀ x ∈ A, m ≤ (T.down B x).card
  pos : ∀ x ∈ A, 0 ≤ p x
  zero : ∃ x ∈ A, p x = 0
  ranked : ∀ x ∈ A, p x ≤ cap L ((A.filter (fun v => p v < p x)).card + 1)

variable {T : Tree} {A S : Finset T.V} {L m : ℕ} {p : T.V → ℤ} {r : ℕ → T.V}

theorem Stock.charged (a : Stock T A S L m p) (o : Order S (fun x => p (T.R.parent x)) r)
    (i : ℕ) :
    m*(A.filter (fun v => p v < p (T.R.parent (r i)))).card ≤ i := by
  let C := A.filter (fun v => p v < p (T.R.parent (r i)))
  have cmp : (∑ _x ∈ C, m) ≤ ∑ x ∈ C, (T.down S x).card :=
    sum_le_sum fun _ hx => a.many _ (mem_filter.mp hx).1
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at cmp
  rw [show (∑ x ∈ C, (T.down S x).card) = _ from
    sum_card_fiberwise_eq_card_filter S C T.R.parent] at cmp
  apply cmp.trans
  apply le_trans _ (o.earlier i)
  apply card_le_card
  intro v hv
  obtain ⟨hit,early⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hit,(mem_filter.mp early).2⟩

#print axioms ordered
#print axioms Stock.charged

end Cut.MixOpen
