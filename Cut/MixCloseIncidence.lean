import Cut.MixCloseWaiting

/-!
Count each arc once at each endpoint. For a function zero outside
the placed set this identity will leave precisely the contributions
from the placed ends of the pending windows.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def incidence (T : Tree) (P : Finset T.V) (f : T.V → ℤ) :=
  ∑ x ∈ arcs T.R P, (f x + f (T.R.parent x))

def mass (T : Tree) (P : Finset T.V) (f : T.V → ℤ) :=
  ∑ x ∈ P, (T.G.degree x : ℤ) * f x

def ends {T : Tree} (path : Bool) (f : T.V → ℤ) (w : Window T) :=
  if path then f w.a + f w.b else f w.a

variable {T : Tree} {P : Finset T.V} {x : T.V} {f : T.V → ℤ}

private theorem degree (T : Tree) (x : T.V) :
    T.G.degree x = (if x = T.R.root then 0 else 1) + (T.down (arcs T.R univ) x).card := by
  rw [arcs_all]
  split
  next eq =>
    subst x
    have same : T.down (univ.erase T.R.root) T.R.root = T.G.neighborFinset T.R.root := by
      ext y
      rw [T.mem_down,SimpleGraph.mem_neighborFinset,T.neighbors,T.R.fixed]
      simp
      grind
    rw [same,T.G.card_neighborFinset_eq_degree,zero_add]
  next ne =>
    have same : T.down (univ.erase T.R.root) x = T.down univ x := by
      ext y
      simp only [T.mem_down,mem_erase,mem_univ,and_true,true_and]
      refine ⟨And.right,fun e => ⟨?_,e⟩⟩
      rintro rfl
      exact ne (e.symm.trans T.R.fixed)
    rw [same,T.degree_children ne,Nat.add_comm]

theorem incidence_all (T : Tree) (f : T.V → ℤ) :
    incidence T univ f = mass T univ f := by
  have one : ∑ x ∈ arcs T.R univ, f x = ∑ x, if x = T.R.root then 0 else f x := by
    have eq : univ.erase T.R.root = univ.filter (fun x => x ≠ T.R.root) := by
      ext
      simp
    rw [arcs_all,eq,sum_filter]
    simp [ite_not]
  unfold incidence mass
  rw [sum_add_distrib,one,← sum_fiberwise (arcs T.R univ) T.R.parent
    (fun x => f (T.R.parent x)),← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  have aux : ∑ y ∈ (arcs T.R univ).filter (fun y => T.R.parent y = x), f (T.R.parent y) =
      ∑ _y ∈ T.down (arcs T.R univ) x, f x :=
    sum_congr rfl (fun _ hy => congrArg f (mem_filter.mp hy).2)
  rw [aux,sum_const,nsmul_eq_mul,degree]
  split <;> simp [add_mul]

theorem incidence_insert (hx : x ∉ P) (f : T.V → ℤ) :
    incidence T (insert x P) f = incidence T P f + ∑ y ∈ near T.R P x, (f x+f y) := by
  unfold incidence
  rw [arcs_insert hx,sum_union (arcs_apart hx),sum_image (child_unique ..)]
  congr 1
  refine sum_congr rfl ?_
  intro y hy
  rcases child_choice (mem_near.mp hy).2 with ⟨e,g⟩|⟨e,g⟩
  · rw [e,g]
  rw [e,g,add_comm]

theorem mass_restrict (P : Finset T.V) (f : T.V → ℤ) :
    incidence T univ (fun x => if x ∈ P then f x else 0) = mass T P f := by
  rw [incidence_all,mass,mass]
  simp only [mul_ite,mul_zero,← sum_filter]
  simp

#print axioms incidence_all
#print axioms incidence_insert

end
end Cut.MixClose
