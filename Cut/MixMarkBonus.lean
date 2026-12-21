import Cut.MixMarkChanges

/-!
Count all successful single-entry offers. This count controls
the number of additional entries in the decomposition, even
without choosing a witness for each of those entries.
-/

namespace Cut.MixMark
open MixMenu Finset Pick MixRepair
open scoped Classical
noncomputable section

theorem once {A : Type*} (u : Finset A) (z : A) :
    Dict.load u (fun a => {a}) z ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact (mem_singleton.mp (mem_filter.mp hi).2).symm.trans (mem_singleton.mp (mem_filter.mp hj).2)

theorem tally_extra {A B : Type*} (w s : Finset A) (f : A → B) (b : Finset B)
    (h : ∀ z ∈ b, ∃ a ∈ s, a ∈ w ∧ f a = z) :
    (b.card:ℝ) ≤ tally s (fun a => {a}) w := by
  let t := s.filter (fun a => ({a} : Finset _) ⊆ w)
  have sub : b ⊆ t.image f := by
    intro z hz
    obtain ⟨a,m,n,e⟩ := h z hz
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨m,singleton_subset_iff.mpr n⟩,e⟩
  have cap : b.card ≤ t.card := (card_le_card sub).trans card_image_le
  exact Nat.cast_le.mpr cap

namespace Store
variable {path : Bool} {X : Type*} [Fintype X] {d : ℕ} (p : Store path X d)
    (c : Rates (volume d))

def privateAsset (a : p.book.Atom) : Asset :=
  match a.2 with
  | none => .length 0
  | some y => y.val

def singles := univ.filter (fun a : p.book.Atom => a.2.isSome)

theorem extra_bound (x : p.book.State c) :
    ((p.bonus c x).card:ℝ) ≤ tally p.singles (fun a => {a}) (wins p.book c x) := by
  refine tally_extra _ _ p.privateAsset _ ?_
  · intro z hz
    obtain ⟨m,absent⟩ := mem_sdiff.mp hz
    obtain ⟨i,hi,h|h⟩ := (p.book.mark_iff c z x).mp ((p.mem_marked c x).mp m)
    · exact False.elim (absent (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,hi⟩))
    let a := p.book.one i ⟨z,hi⟩
    have m1 : a ∈ p.singles := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have m2 : a ∈ wins p.book c x := mem_filter.mpr ⟨mem_univ _,h⟩
    exact ⟨a,m1,m2,rfl⟩

end Store

namespace Library

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

def singles := univ.filter (fun a : p.pool.store.book.Atom => a.2.isSome)

def countExtra (x : p.State c) :=
  tally p.singles (fun a => {a}) (wins p.pool.store.book c x)

theorem extra_stable : Stable (degree (width r)) (p.countExtra c) := by
  simpa only [mul_one] using
    (wins_narrow p.pool.store.book c).tally_stable (Cut.MixMark.once p.singles)

theorem extra_mean : (menus (p.menu c)).avg (p.countExtra c) ≤
    c.ψ * (1000*(M.toNat : ℝ)*(width r + (1:ℝ))) := by
  unfold countExtra
  rw [tally_mean]
  have size := (card_le_univ p.singles).trans (p.pool.store.book.size.trans
    (Nat.mul_le_mul_right _ p.count))
  refine le_trans (b := ∑ _ ∈ p.singles, c.ψ) (sum_le_sum ?_) ?_
  · rintro ⟨i,_|y⟩ h
    · simp [singles] at h
    refine le_of_eq ?_
    have e : (fun x => ({p.pool.store.book.one i y} : Finset _) ⊆ wins p.pool.store.book c x) =
        p.pool.store.book.extra c i y := by
      funext x
      simp [wins,Book.extra]
    refine (congrArg (prob (menus (p.menu c))) e).trans ?_
    exact rekey (p.pool.store.book.extra_chance c i y)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast size) c.pos.le

theorem extra_bound (x : p.State c) :
    ((p.pool.store.bonus c x).card:ℝ) ≤ p.countExtra c x :=
  p.pool.store.extra_bound c x

#print axioms extra_stable
#print axioms extra_mean
#print axioms extra_bound

end Library
end
end Cut.MixMark
