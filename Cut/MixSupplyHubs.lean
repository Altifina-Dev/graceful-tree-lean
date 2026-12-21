import Cut.MixSupplyMass

/-!
Choose all hubs before fixing later small fractions. The cutoff is
allowed to vary slowly. Inserting the root as one more hub makes
every component after removal point toward a hub.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

structure Hubs (T : Family) (H : Sets T) : Prop where
  root : ∀ i, (T i).R.root ∈ H i
  tiny : Tiny (orders T) (fun i => (H i).card)
  control : ∀ a : ℕ, ∃ b : ℕ, ∀ᶠ i in U, ∀ s : Finset (T i).V,
    b*s.card < (T i).size → a*(T i).mass (s \ H i) < (T i).size

variable {T : Family} {H : Sets T}

theorem Hubs.small (h : Hubs T H) (s : Sets T)
    (tiny : Tiny (orders T) (fun i => (s i).card)) :
    Tiny (orders T) (fun i => (T i).mass (s i \ H i)) := by
  intro a
  obtain ⟨b,good⟩ := h.control a
  exact (good.and (tiny b)).mono fun i g => g.1 (s i) g.2

theorem Hubs.off (h : Hubs T H) (s : Sets T)
    (tiny : Tiny (orders T) (fun i => (s i).card))
    (off : ∀ᶠ i in U, Disjoint (s i) (H i)) :
    Tiny (orders T) (fun i => (T i).mass (s i)) := by
  apply (h.small s tiny).mono
  exact off.mono (fun i dis => by rw [sdiff_eq_self_of_disjoint dis])

theorem hubs (a : Mixed T) :
    ∃ (H : Sets T) (f : ℕ → ℕ), Hubs T H ∧ Grows f ∧
      ∀ i, H i = insert (T i).R.root ((T i).high (f i)) := by
  obtain ⟨f,g,regular⟩ := tail_cutoff (fun d i => (T i).tail d) a.grows
    (fun i => (T i).tail_total 0)
  let H (i : ℕ) := insert (T i).R.root ((T i).high (f i))
  refine ⟨H,f,⟨fun _ => mem_insert_self _ _,?_,?_⟩,g,fun _ => rfl⟩
  · apply ((high_tiny a g).add (a.grows.const 1)).mono
    exact Eventually.of_forall fun _ => card_insert_le _ _
  intro k
  obtain ⟨D,safe⟩ := regular (2*k)
  refine ⟨2*k*D,((g D).and safe).mono ?_⟩
  intro i hi s bound
  have cmp := (T i).compare hi.1 (subset_insert (T i).R.root _) s
  have scaled := Nat.mul_le_mul_left (2*k) cmp
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc (2*k) D] at scaled
  have cut : 2*k*(T i).tail D < 2*k*(T i).tail (f i) + (T i).size := hi.2
  simp only [Nat.mul_assoc] at scaled cut bound
  unfold H
  omega

#print axioms Hubs.off
#print axioms hubs

end Cut.MixSupply
