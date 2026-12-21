import Cut.BoundaryHigh

/-!
Physical payments at the distinct sites holding tasks. The parent
is the assigned site even when the absolute difference reverses
the sign that would occur in a block matching.
-/

namespace Cut.Boundary
open ScaleHigh Piles BalanceDepth List

variable {V C : Type*}

def placed (f : Frame V C) (vs : List V) :=
  vs.flatMap (fun x => (f.task x).toList.map (Prod.mk x))

def taskParent (P S : ℤ) (t : V → ℤ) (z : V × Task) := 2*b0 P S-t z.1

def taskSlot (t : V → ℤ) (i : Bool) (z : V × Task) :=
  let l := z.2.link (t z.1)
  if i then l.input else l.output

def taskPay (P S : ℤ) (t : V → ℤ) (zs : List (V × Task)) :=
  zs.flatMap (fun z => batch (taskParent P S t z) (coord P S true (taskSlot t true z)))

variable {f : Frame V C} {S P : ℤ} {eligible : ℤ → Prop} {t : V → ℤ}
  {xs : List Slot} {ys ds : List ℤ} {rs : List Leaf} {ts : List Task}

theorem mem_placed {vs : List V} {z : V × Task} :
    z ∈ placed f vs ↔ z.1 ∈ vs ∧ f.task z.1 = some z.2 := by
  cases z
  simp [placed,mem_flatMap,eq_comm]

theorem placed_tasks (f : Frame V C) (vs : List V) :
    (placed f vs).map Prod.snd = attached f vs := by
  unfold placed attached
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    rw [flatMap_cons,map_append,ih,flatMap_cons]
    simp [Function.comp_def]

variable [Fintype V]

theorem task_paid (p : Filling S xs ys ds rs ts) (a : AttachedTo f S xs ts)
    (even : ∀ x, t x%2 = 0)
    (room : ∀ x, 4*R S < t x ∧ t x + 2*R S < 2*Q0 P S) (i : Bool) :
    ((taskPay P S t (placed f (vertices V))).map (read i)).Perm
      (column P S i ((placed f (vertices V)).map (taskSlot t i))) := by
  have e (z : V × Task) (_ : z ∈ placed f (vertices V)) : taskParent P S t z%2 = 0 := by
    have := even z.1
    unfold taskParent
    omega
  refine (paid_batches (taskParent P S t) (fun z => coord P S true (taskSlot t true z))
    e i).trans (Perm.of_eq ?_)
  rw [column,map_map]
  congr 1
  apply map_congr_left
  intro z hz
  have good := p.good _ (a.mem (mem_placed.mp hz).2)
  cases i
  · have eq := good.length p.large (room z.1).1 (room z.1).2
    simp only [taskSlot,coord,taskParent,Function.comp_apply,Bool.false_eq_true,
      ↓reduceIte,zero_add]
    rw [abs_sub_comm]
    exact eq
  · rfl

theorem task_charge (p : Filling S xs ys ds rs ts) (a : AttachedTo f S xs ts)
    (unique : Function.Injective t)
    (sites : ∀ x u, f.task x = some u → eligible (4*b0 P S-2*t x)) :
    Charges eligible 3 (taskPay P S t (placed f (vertices V))) := by
  refine charges_batches (n := 1) (taskParent P S t)
    (fun z => coord P S true (taskSlot t true z)) ?_ ?_
  · intro z hz
    rw [show 2*taskParent P S t z = 4*b0 P S-2*t z.1 by unfold taskParent; omega]
    exact sites _ _ (mem_placed.mp hz).2
  · intro z hz
    have nd : (placed f (vertices V)).Nodup := by
      have g := a.tasks.symm.nodup p.unique
      rw [← placed_tasks] at g
      exact Nodup.of_map _ g
    let pred (w : V × Task) := 2*taskParent P S t w == 2*taskParent P S t z
    have sub : (placed f (vertices V)).filter pred ⊆ [z] := by
      intro w hw
      obtain ⟨hit,eq⟩ := mem_filter.mp hw
      have same : w.1 = z.1 := by
        apply unique
        simp only [pred,beq_iff_eq,taskParent] at eq
        omega
      have b := (mem_placed.mp hit).2
      rw [same,(mem_placed.mp hz).2] at b
      exact mem_singleton.mpr (Prod.ext same (Option.some.inj b.symm))
    exact (subperm_of_subset (nd.filter pred) sub).length_le

#print axioms task_paid
#print axioms task_charge

end Cut.Boundary
