import Cut.MixMenuLift

/-!
Extra permissions may be generated separately and combined with
the initial menus. No conditioning of the initial marks is needed.
-/

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

variable {A B I J : Type*}

def left (I J : Type*) : I ↪ I ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
def right (I J : Type*) : J ↪ I ⊕ J := ⟨Sum.inr,Sum.inr_injective⟩

abbrev first (x : I ⊕ J → A × B) : I → A := view (left I J) Prod.fst x
abbrev second (x : I ⊕ J → A × B) : J → B := view (right I J) Prod.snd x

theorem Uses.viewed {s : Finset I} {f : (I → A) → Prop} (d : Uses s f)
    (e : I ↪ J) (r : B → A) : Uses (s.map e) (fun x => f (view e r x)) := by
  intro x y g
  exact d _ _ fun i hi => congrArg r (g _ (mem_map_of_mem e hi))

theorem apart (s : Finset I) (t : Finset J) :
    Disjoint (s.map (left I J)) (t.map (right I J)) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨j,_,e⟩ := mem_map.mp hb
  cases e

variable [Inhabited A] [Inhabited B] (p : I → Law A) (q : J → Law B)

def combine : I ⊕ J → Law (A × B)
  | .inl i => (p i).map (fun a => (a,default))
  | .inr j => (q j).map (fun b => (default,b))

theorem keep_left : Restricts p (combine p q) (left I J) Prod.fst := by
  constructor
  · intro i y hy
    obtain ⟨x,h,rfl⟩ := (Law.mem_map (p i) (g := fun a => (a,(default : B)))).mp hy
    exact h
  intro i x
  simp [left,combine,prob]

theorem keep_right : Restricts q (combine p q) (right I J) Prod.snd := by
  constructor
  · intro j y hy
    obtain ⟨x,h,rfl⟩ := (Law.mem_map (q j) (g := fun b => ((default : A),b))).mp hy
    exact h
  intro j x
  simp [right,combine,prob]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem combined (f : (I → A) → Prop) (g : (J → B) → Prop) :
    prob (menus (combine p q)) (fun x => f (first x) ∧ g (second x)) =
      prob (menus p) f * prob (menus q) g := by
  have a : Uses univ f := fun x y h => by rw [show x = y from funext fun _ => h _ (mem_univ _)]
  have b : Uses univ g := fun x y h => by rw [show x = y from funext fun _ => h _ (mem_univ _)]
  have dep : Depends (combine p q) (univ.map (left I J)) (fun x => hit (f (first x))) :=
    fun x _ y _ h => congrArg hit (propext (a.viewed _ Prod.fst x y h))
  have dep' : Depends (combine p q) (univ.map (right I J)) (fun x => hit (g (second x))) :=
    fun x _ y _ h => congrArg hit (propext (b.viewed _ Prod.snd x y h))
  unfold prob
  simp_rw [hit_and]
  rw [menus_mul _ dep dep' (apart _ _)]
  exact congrArg₂ (· * ·) ((keep_left p q).avg (fun a => hit (f a)))
    ((keep_right p q).avg (fun b => hit (g b)))

#print axioms combined

end
end Cut.MixMenu
