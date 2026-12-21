import Cut.MixMenuMarks

/-!
Preserve an entire finite law under restriction to the old coordinates
when additional independent menus are introduced. It suffices to
compare point tests, since the total mass on the old support is one.
-/

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

variable {A B I J : Type*}

theorem point_prob (p : Law A) {x : A} (hx : x ∈ p.supp) :
    prob p (fun y => y = x) = p.mass x := by
  unfold prob Law.avg
  rw [sum_eq_single_of_mem x hx]
  · simp
  intro j _ hj
  simp [hj]

theorem same_law (p : Law A) (q : Law B) (read : B → A)
    (support : ∀ b ∈ q.supp, read b ∈ p.supp)
    (point : ∀ a ∈ p.supp, prob q (fun b => read b = a) = p.mass a)
    (f : A → ℝ) : q.avg (fun b => f (read b)) = p.avg f := by
  calc
    _ = q.avg (fun b => ∑ a ∈ p.supp, hit (read b = a) * f a) := by
      apply q.avg_congr
      intro b hb
      rw [sum_eq_single_of_mem (read b) (support b hb)]
      · simp
      intro a _ h
      simp [Ne.symm h]
    _ = _ := by
      rw [Law.avg_sum q p.supp (fun b a => hit (read b = a) * f a)]
      exact sum_congr rfl fun a ha =>
        (q.avg_mul _ (f a)).trans (congrArg (· * f a) (point a ha))

structure Restricts (p : I → Law A) (q : J → Law B) (e : I ↪ J) (r : B → A) : Prop where
  supp : ∀ i, ∀ b ∈ (q (e i)).supp, r b ∈ (p i).supp
  point : ∀ i a, prob (q (e i)) (fun b => r b = a) = prob (p i) (fun z => z = a)

variable [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

variable {p : I → Law A} {q : J → Law B} {e : I ↪ J} {r : B → A}

def view (e : I ↪ J) (r : B → A) (x : J → B) : I → A := fun i => r (x (e i))

theorem Restricts.supp_view (h : Restricts p q e r) {x : J → B} (hx : x ∈ (menus q).supp) :
    view e r x ∈ (menus p).supp :=
  (mem_menus p).mpr fun i => h.supp i _ ((mem_menus q).mp hx _)

theorem Restricts.avg (h : Restricts p q e r) (f : (I → A) → ℝ) :
    (menus q).avg (fun x => f (view e r x)) = (menus p).avg f := by
  refine same_law _ _ _ (fun _ hx => h.supp_view hx) ?_ f
  intro a ha
  have asAll : (fun x => view e r x = a) =
      fun x => ∀ i ∈ (univ : Finset I), r (x (e i)) = a i := by
    funext x
    simp [funext_iff,view]
  rw [asAll]
  let g (i : I) (x : J → B) := r (x (e i)) = a i
  have dep (i) : Uses {e i} (g i) := by
    intro x y he
    unfold g
    rw [he _ (mem_singleton_self _)]
  rw [prob_prod q univ (fun i => {e i}) g (fun i _ => dep i)
    (fun i _ j _ ne => by simp [e.injective.ne ne.symm])]
  have every : pass univ a = fun y => y = a := by
    funext y
    simp [pass,funext_iff]
  rw [← point_prob (menus p) ha,← every,joint]
  apply prod_congr rfl
  intro i _
  exact (menus_single q (e i) (fun b => hit (r b = a i))).trans (h.point i _)

#print axioms Restricts.avg

end
end Cut.MixMenu
