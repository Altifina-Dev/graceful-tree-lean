import Cut.RestorePositions

/-!
Glue the outer assignment and the common-interval assignment. Match the
resulting positions to the individual remaining leaves at each parent.
-/

namespace Cut.Restore
open Finset
open Cut.Hall (Entry Assignment Placement)
open Cut.Hall.Walk (tally Counts)

theorem splice {X Y : Type*} {S T R : Set ℤ} (e : X ≃ S) (f : Y ≃ T)
    (dis : Disjoint S T) (eq : S ∪ T = R) :
    ∃ h : X ⊕ Y ≃ R, ∀ z, (h z).val = Sum.elim (fun x => (e x).val) (fun y => (f y).val) z := by
  classical
  subst R
  refine ⟨(Equiv.sumCongr e f).trans (Equiv.Set.union dis).symm, ?_⟩
  rintro (x | y) <;> rfl

variable {X Y U : Type*} [Fintype U]

private theorem fiber_size (hi : X → Bool) (d : X → ℤ)
    (b : Bool) (i : ℤ) (S : Finset X) :
    (Fintype.card {u : S // (hi u.val, d u.val) = (b, i)} : ℤ) =
      if b then (tally S hi d).2 i else (tally S hi d).1 i := by
  rw [Fintype.card_subtype]
  change ((S.attach.filter fun u => (hi u.val, d u.val) = (b, i)).card : ℤ) = _
  rw [filter_attach (fun u => (hi u, d u) = (b, i)) S, card_map, card_attach]
  cases b <;> simp only [Prod.mk.injEq, tally, if_true, Bool.false_eq_true, if_false]

private theorem match_sum (A : Finset X) (B : Finset Y)
    (u : X → Bool) (i : X → ℤ) (v : Y → Bool) (j : Y → ℤ)
    (hi : U → Bool) (d : U → ℤ) (eq : tally A u i + tally B v j = tally univ hi d) :
    ∃ e : U ≃ A ⊕ B, ∀ z, Sum.elim (fun a : A => (u a.val, i a.val))
      (fun b : B => (v b.val, j b.val)) (e z) = (hi z, d z) := by
  let f (z : U) := (hi z, d z)
  let g := Sum.elim (fun a : A => (u a.val, i a.val)) (fun b : B => (v b.val, j b.val))
  have card (w : Bool × ℤ) : Fintype.card {z // f z = w} = Fintype.card {z // g z = w} := by
    obtain ⟨b, k⟩ := w
    rw [Fintype.card_congr (Equiv.subtypeSum (p := fun z => g z = (b,k))), Fintype.card_sum]
    apply Int.ofNat_inj.mp
    change _ = ((Fintype.card {a : A // (u a.val, i a.val) = (b, k)} +
      Fintype.card {c : B // (v c.val, j c.val) = (b, k)} : ℕ) : ℤ)
    rw [Nat.cast_add, fiber_size, fiber_size, Fintype.card_subtype]
    simp only [f, Prod.mk.injEq]
    cases b
    · exact congrArg (fun c : Counts => c.1 k) eq.symm
    · exact congrArg (fun c : Counts => c.2 k) eq.symm
  let e (w : Bool × ℤ) := Fintype.equivOfCardEq (card w)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem offset_disjoint (a : ℤ) {S T : Set ℤ} (h : Disjoint S T) :
    Disjoint ((fun x => a + x) '' S) ((fun x => a + x) '' T) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, e⟩ ⟨z, hz, e'⟩
  have eq : x = z := add_left_cancel (e.trans e'.symm)
  exact Set.disjoint_left.mp h (eq ▸ hx) hz

variable {a I V Q : ℤ} {T : Finset ℤ} {u v : ℤ → Bool} {fee : ℕ → ℕ} {σ : ℤ → ℤ}
    {G : Finset Entry} {R : Set ℤ}

private theorem partition (h : free I Q T u \ outer I V Q T u = R) :
    Disjoint (outer I V Q T u) R ∧ outer I V Q T u ∪ R = free I Q T u := by
  rw [← h]
  exact ⟨Set.disjoint_sdiff_right, Set.union_diff_cancel (fun _ hx => hx.1)⟩

theorem Filling.named (f : Filling a Q I V T u v fee σ) (hi : U → Bool) (d : U → ℤ)
    (lab : free I Q T u \ outer I V Q T u = R) (len : free I Q T v \ outer I V Q T v = R)
    (g : Assignment G a Q R (tally univ hi d - payment I V T u v σ)) :
    ∃ (label : U ≃ ((fun x => a + x) '' free I Q T u)) (length : U ≃ free I Q T v),
      ∀ z, (((label z).val - Placement.parent a Q (hi z) (d z)).natAbs : ℤ) = (length z).val := by
  obtain ⟨disL, eqL⟩ := partition lab
  obtain ⟨disR, eqR⟩ := partition len
  obtain ⟨label, hl⟩ := splice (f.labels.equiv _) (g.labels.equiv _) (offset_disjoint a disL)
    ((Set.image_union _ _ _).symm.trans (congrArg (Set.image (fun x => a + x)) eqL))
  obtain ⟨length, hr⟩ := splice (f.lengths.equiv _) (g.lengths.equiv _) disR eqR
  obtain ⟨e, he⟩ := match_sum (work I V T) G (side T u v σ) (change T u σ)
    Entry.high Entry.d hi d (by rw [g.counts]; exact add_sub_cancel _ _)
  refine ⟨e.trans label, e.trans length, ?_⟩
  intro z
  change (((label (e z)).val - _).natAbs : ℤ) = (length (e z)).val
  rw [hl,hr]
  have h := he z
  cases hz : e z with
  | inl x =>
    rw [hz] at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rw [← h₁, ← h₂]
    exact f.actual _ x.property
  | inr y =>
    rw [hz] at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rw [← h₁, ← h₂]
    exact g.actual _ y.property

#print axioms Filling.named

end Cut.Restore
