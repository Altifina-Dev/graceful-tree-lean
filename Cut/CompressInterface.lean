import Cut.RestoreOrders
import G57.SkeletonRoot

/-!
Interface between compression of the site tree, labeling the
retained vertices, and restoration in signed coordinates.
-/

namespace Cut.Compress

open G57 Restore.Signed

variable {V : Type*}

def Proper (R : Rooting V) (χ : V → Bool) :=
  ∀ x, x ≠ R.root → χ (R.parent x) = !(χ x)

def cost (R : Rooting V) (f : V → ℤ) (x : V) := mag (f x - f (R.parent x))

def old {U : Type*} (f : U → Anchor) (a Q : ℤ) (z : U) := (f z).label a Q

variable [Fintype V]

structure Result (R : Rooting V) (S : Finset V) (χ : V → Bool) (K : Finset V)
    (T : Rooting ↥K) (w x : ↥K) : Prop where
  sites : S ⊆ K
  small : K.card ≤ 300*S.card
  root : T.root.val = R.root
  first : T.parent w = T.root
  second : T.parent x = w
  apart : w ≠ T.root ∧ x ≠ w ∧ x ≠ T.root
  proper : Proper T (fun z => χ z.val)
  plan : ∀ (I : ℕ) (a Q : ℤ) (f : ↥K → Anchor),
    (∀ z, mag (f z).x ≤ I ∧ (4 : ℤ) ∣ (f z).x) →
    (∀ z, z.val ∉ S → z ≠ x → (f z).high = true ∧ (f z).x ≠ 0) →
    Function.Injective (old f a Q) →
    ∃ rs : List Order, (∀ r ∈ rs, r.valid I) ∧ nodes rs = Fintype.card V - K.card ∧
      ∀ L, Run rs L → ∃ g : V → ℤ, (∀ z : ↥K, g z.val = old f a Q z) ∧
        (Finset.univ.toList.map g).Perm (Finset.univ.toList.map (old f a Q) ++
          L.map (Edge.atLabel a Q)) ∧
        (Finset.univ.toList.map (cost R g)).Perm
          (Finset.univ.toList.map (cost T (old f a Q)) ++ L.map (Edge.length a Q))

def Principle : Prop :=
  ∀ (R : Rooting V) (S : Finset V) (χ : V → Bool), Proper R χ → R.root ∈ S →
    (∃ v ∈ S, v ≠ R.root ∧ χ v = χ R.root) →
    ∃ (K : Finset V) (T : Rooting ↥K) (w x : ↥K), Result R S χ K T w x

end Cut.Compress
