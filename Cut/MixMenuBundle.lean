import Cut.MixMenuSites

/-!
Grouping contacts. A successful authorization takes its entries out
of the individual supply. In expectation it takes out exactly the
amount charged to that group in the demand calculation.
-/

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

structure Bundle (I A G V B S : Type*) [Fintype I] [Fintype S] [DecidableEq I] where
  old : I → Law A
  accept : V → (I → A) → Prop
  uses : V → Finset I
  depends : ∀ v, Uses (uses v) (accept v)
  groups : G → Finset V
  extra : Sites G B S
  base : ∀ g, prob (menus old) (fun x => ∀ v ∈ groups g, accept v x) = extra.base g
  same : ∀ g k v, v ∈ groups g → v ∈ groups k → extra.block g = extra.block k
  distinct : ∀ g k v, v ∈ groups g → v ∈ groups k → extra.site g = extra.site k → g = k

namespace Bundle

variable {I A G V B S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (p : Bundle I A G V B S)

abbrev State (I A G B S : Type*) := I ⊕ (G ⊕ B) → A × Option S

def given (g : G) (x : State I A G B S) :=
  (∀ v ∈ p.groups g, p.accept v (first x)) ∧ p.extra.grant g (second x)

def spare (v : V) (x : State I A G B S) :=
  p.accept v (first x) ∧ ¬ ∃ g, v ∈ p.groups g ∧ p.given g x

def ready : V ⊕ G → State I A G B S → Prop
  | .inl v => p.spare v
  | .inr g => p.given g

def own : V ⊕ G → Finset V
  | .inl v => {v}
  | .inr g => p.groups g

theorem unique {g k : G} {v : V} {x : State I A G B S}
    (h : v ∈ p.groups g) (j : v ∈ p.groups k) (a : p.given g x) (b : p.given k x) :
    g = k :=
  p.distinct _ _ _ h j (p.extra.single (p.same _ _ _ h j) a.2 b.2)

theorem compatible {u w : V ⊕ G} {x : State I A G B S} (a : p.ready u x)
    (b : p.ready w x) (ne : u ≠ w) : Disjoint (p.own u) (p.own w) := by
  refine disjoint_left.mpr ?_
  cases u with
  | inl v =>
    intro i hi hj
    change i ∈ ({v} : Finset V) at hi
    obtain rfl := mem_singleton.mp hi
    cases w with
    | inl z => exact ne (congrArg _ (mem_singleton.mp hj))
    | inr k => exact a.2 ⟨k,hj,b⟩
  | inr g =>
    intro i hi hj
    cases w with
    | inl v =>
      change i ∈ ({v} : Finset V) at hj
      obtain rfl := mem_singleton.mp hj
      exact b.2 ⟨g,hi,a⟩
    | inr k => exact ne (congrArg _ (p.unique (g := g) (k := k) hi hj a b))

variable [Inhabited A] [Fintype G] [Fintype B]

def laws := combine p.old p.extra.laws

theorem allocated (g : G) :
    prob (menus p.laws) (p.given g) = p.extra.demand g := by
  unfold given laws
  rw [combined p.old p.extra.laws (fun x => ∀ v ∈ p.groups g, p.accept v x)
    (p.extra.grant g),p.base]
  exact p.extra.allocated g

def through (v : V) := univ.filter (fun g => v ∈ p.groups g)

theorem used (v : V) :
    prob (menus p.laws) (fun x => ∃ g, v ∈ p.groups g ∧ p.given g x) =
      ∑ g ∈ p.through v, p.extra.demand g := by
  have e : (fun x => ∃ g, v ∈ p.groups g ∧ p.given g x) =
      fun x => ∃ g ∈ p.through v, p.given g x := by simp [through]
  rw [e,prob_sum (menus p.laws) (p.through v) p.given]
  · exact sum_congr rfl fun g _ => p.allocated g
  exact fun _ _ _ hg _ hk => p.unique (mem_filter.mp hg).2 (mem_filter.mp hk).2

#print axioms allocated
#print axioms used

end Bundle
end
end Cut.MixMenu
