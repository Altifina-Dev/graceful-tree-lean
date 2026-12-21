import Cut.PickCompose

/-!
Sample each coordinate in turn. Partial runs start at a supported
configuration so that the observable only needs to be defined correctly
on supported states.
-/

namespace Cut.Pick

open Finset
noncomputable section

variable {I A J : Type*} [DecidableEq I] (p : I → Law A)

def baseline (i : I) := (p i).nonempty.choose

def draw : List I → (I → A) → Law (I → A)
  | [], x => Law.point x
  | i :: l, x => (p i).bind (fun a => draw l (Function.update x i a))

variable [Fintype I]

def menus := draw p univ.toList (baseline p)

omit [Fintype I] in
theorem update_supp {x : I → A} (hx : ∀ i, x i ∈ (p i).supp)
    {i : I} {a : A} (ha : a ∈ (p i).supp) : ∀ j, Function.update x i a j ∈ (p j).supp := by
  intro j
  by_cases e : j = i
  · subst j
    simpa using ha
  simpa [Function.update_of_ne e] using hx j

omit [Fintype I] in
theorem mem_draw {x y : I → A} (hx : ∀ i, x i ∈ (p i).supp) (l : List I) :
    y ∈ (draw p l x).supp ↔ (∀ i, y i ∈ (p i).supp) ∧ ∀ i ∉ l, y i = x i := by
  induction l generalizing x with
  | nil =>
    simp only [draw,Law.point,mem_singleton,List.not_mem_nil,not_false_eq_true,
      forall_const]
    exact ⟨by rintro rfl; exact ⟨hx,fun _ => rfl⟩,fun h => funext h.2⟩
  | cons i l ih =>
    rw [draw,Law.mem_bind]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨hy,e⟩ := (ih (update_supp p hx ha)).mp h
      refine ⟨hy,fun j hj => ?_⟩
      simp only [List.mem_cons,not_or] at hj
      rw [e j hj.2,Function.update_of_ne hj.1]
    rintro ⟨hy,e⟩
    refine ⟨y i,hy i,(ih (update_supp p hx (hy i))).mpr ⟨hy,fun j hj => ?_⟩⟩
    by_cases h : j = i
    · subst j
      simp
    rw [Function.update_of_ne h,e j (by simp [h,hj])]

theorem mem_menus {x : I → A} :
    x ∈ (menus p).supp ↔ ∀ i, x i ∈ (p i).supp := by
  have good : ∀ i, baseline p i ∈ (p i).supp := fun i => (p i).nonempty.choose_spec
  simp [menus,mem_draw p good]

theorem baseline_mem : baseline p ∈ (menus p).supp :=
  (mem_menus p).mpr (fun i => (p i).nonempty.choose_spec)

theorem update_mem {x : I → A} (hx : x ∈ (menus p).supp)
    {i : I} {a : A} (ha : a ∈ (p i).supp) :
    Function.update x i a ∈ (menus p).supp :=
  (mem_menus p).mpr (update_supp p ((mem_menus p).mp hx) ha)

def Depends (t : Finset I) (f : (I → A) → ℝ) : Prop :=
  ∀ x ∈ (menus p).supp, ∀ y ∈ (menus p).supp,
    (∀ i ∈ t, x i = y i) → f x = f y

#print axioms mem_menus

end
end Cut.Pick
