import Cut.MixMenuPair

/-!
A block first selects a site. Each contact at that site may then
be thinned separately. This avoids building a common partition
of an interval from all the authorization thresholds.
-/

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

structure Sites (G B S : Type*) [Fintype S] where
  block : G → B
  site : G → S
  capacity : Offer S
  base : G → ℝ
  demand : G → ℝ
  pos : ∀ g, 0 ≤ base g
  lo : ∀ g, 0 ≤ demand g
  fits : ∀ g, demand g ≤ base g * capacity.weight (site g)

namespace Sites

variable {G B S : Type*} [Fintype S] (p : Sites G B S)

def bias (g : G) := p.demand g / (p.base g * p.capacity.weight (p.site g))

theorem bias_ok (g : G) : 0 ≤ p.bias g ∧ p.bias g ≤ 1 := by
  have cap := mul_nonneg (p.pos g) (p.capacity.pos (p.site g))
  refine ⟨div_nonneg (p.lo _) cap,?_⟩
  rcases cap.eq_or_lt with h|h
  · rw [bias,← h,div_zero]
    exact zero_le_one
  exact (div_le_one h).mpr (p.fits g)

theorem restore (g : G) :
    p.base g * (p.bias g * p.capacity.weight (p.site g)) = p.demand g := by
  have cap := mul_nonneg (p.pos g) (p.capacity.pos (p.site g))
  rw [mul_comm (p.bias g),← mul_assoc,bias]
  rcases cap.eq_or_lt with h|h
  · have d := (p.lo g).antisymm ((p.fits g).trans_eq h.symm)
    rw [← h,zero_mul,← d]
  exact mul_div_cancel₀ _ h.ne'

def plan : G ⊕ B → Offer S
  | .inl g => Offer.single (p.site g) (p.bias g) (p.bias_ok g).1 (p.bias_ok g).2
  | .inr _ => p.capacity

def laws (i : G ⊕ B) := (p.plan i).law

def watch (g : G) : Finset (G ⊕ B) := {.inl g,.inr (p.block g)}

def grant (g : G) := pass (p.watch g) (fun _ => some (p.site g))

theorem local_grant (g : G) : Uses (p.watch g) (p.grant g) := by
  intro x y h
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem single {g k : G} {x : G ⊕ B → Option S} (bg : p.block g = p.block k)
    (a : p.grant g x) (b : p.grant k x) : p.site g = p.site k := by
  have eq := a (.inr (p.block k)) (by simp [watch,bg])
  exact Option.some.inj (eq.symm.trans (b _ (by simp [watch])))

variable [Fintype G] [Fintype B]

theorem allocated (g : G) :
    p.base g * prob (menus p.laws) (p.grant g) = p.demand g := by
  unfold grant
  rw [joint]
  simp_rw [laws,Offer.exact]
  simpa [watch,plan,Offer.single] using p.restore g

#print axioms allocated
#print axioms single

end Sites
end
end Cut.MixMenu
