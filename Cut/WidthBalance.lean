import Cut.WidthReady

/-!
The degree test for the color class containing the marks. An ordinary
step hits this class once. Half the exceptional steps miss it, and
half hit it twice, so their total is unchanged.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)

theorem sum_same {α : Type*} (xs : List α) (f : α → ℤ) (c : ℤ)
    (hc : ∀ i ∈ xs, f i = c) : (xs.map f).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi,hxs⟩ := List.forall_mem_cons.mp hc
    rw [List.map_cons,List.sum_cons,hi,ih hxs,List.length_cons,Nat.cast_succ,add_mul,one_mul,
      add_comm c]

theorem ready_components (s : Bool) (marks : (d.used s).marks.length+1 = 2*I.components s) :
    (d.used s).edges.length+I.components s = (d.used s).x.length+(d.used s).y.length := by
  have he := (paths d).degree s (fun _ => 1)
  unfold Opening.balance at he
  rw [sum_same _ _ 1 (fun _ _ => rfl),sum_same _ _ 1 (fun _ _ => rfl),
    sum_same _ _ (1+1) (fun _ _ => rfl),sum_same _ _ 1 (fun _ _ => rfl)] at he
  simp only [sub_self,sum_const_zero,mul_one] at he
  omega

def halfSign (r j : ℕ) : ℤ := if j < r then 1 else -1

theorem half_cancel (d : ℕ) (even : d % 2 = 0) :
    ((List.range d).map (halfSign (d/2))).sum = 0 := by
  let r := d/2
  have e : d = r+r := by unfold r; omega
  change ((List.range d).map (halfSign r)).sum = 0
  rw [e,List.range_add,List.map_append,List.sum_append,List.map_map]
  rw [sum_same (List.range r) (halfSign r) 1 (fun i hi => if_pos (List.mem_range.mp hi)),
    sum_same _ (halfSign r ∘ fun x => r+x) (-1) (fun i _ => if_neg (show ¬r+i < r by omega))]
  omega

def hit (s : Bool) (v : Vertex) : ℤ := if v.side = s ∧ v.color = s then 1 else 0
def excess (s : Bool) (e : Step) : ℤ :=
  hit s e.1 + hit s e.2 - if e.1.side = s then 1 else 0

theorem zero_excess (s : Bool) {xs : List Step} (ok : ∀ e ∈ xs, crossing e) :
    (xs.map (excess s)).sum = 0 := by
  rw [sum_same xs _ 0]
  · simp
  intro e he
  obtain ⟨a,b⟩ := ok e he
  unfold excess hit
  rw [← a]
  by_cases hs : e.1.side = s
  · cases h₁ : e.1.color <;> cases h₂ : e.2.color <;> cases s <;> simp [h₁,h₂,hs] at b ⊢
  · simp [hs]

theorem step_excess (s : Bool) : (d.steps.map (excess s)).sum = 0 := by
  have shorts : ∀ e ∈ I.short.flatMap d.directed, crossing e := by
    intro e he
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    exact (d.directed_spec hi).1.cross _ he
  have twigs : ∀ e ∈ (List.range I.n).flatMap (fun j => d.twigSteps j false ++ d.twigSteps j true),
      crossing e := by
    intro e he
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
    exact (List.mem_append.mp he).elim ((d.twig_route (List.mem_range.mp hj) false).cross e)
      ((d.twig_route (List.mem_range.mp hj) true).cross e)
  rw [Initial.Placement.steps,List.map_append,List.map_append,List.sum_append,List.sum_append,
    zero_excess _ shorts,zero_excess _ twigs,zero_add,zero_add,flat_sum]
  have eq : I.extras.map (fun i => ((d.auxSteps i).map (excess s)).sum) =
      I.extras.map (fun i => if s then halfSign (I.d/2) i.val else 0) := by
    apply List.map_congr_left
    intro i hi
    rw [Initial.Placement.auxSteps,List.map_append,List.map_append,List.sum_append,List.sum_append,
      zero_excess _ (d.extra_route hi false).rev.cross,zero_excess _ (d.extra_route hi true).cross]
    cases s <;> by_cases hj : i.val < I.d/2 <;>
      simp [excess,hit,Initial.special,Initial.exColor,halfSign,hj]
  rw [eq]
  cases s
  · simp only [Bool.false_eq_true,if_false]
    rw [sum_same _ _ 0 (fun _ _ => rfl),mul_zero]
  · have hh := (I.extras_range.map (halfSign (I.d/2))).sum_eq
    rw [List.map_map,half_cancel _ I.inner.copies.even] at hh
    exact hh

def atX (xs : List ℕ) (i : ℕ) : ℤ := if i ∈ xs then 1 else 0

theorem point_hit (nd : ((d.used s).x ++ (d.used s).y).Nodup) {v : Vertex}
    (hv : v ∈ d.points) : localValue s (atX (d.used s).x) v = hit s v := by
  by_cases hs : v.side = s
  · by_cases hc : v.color = s
    · have h : v.rank ∈ (d.used s).x :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hv,by simp [hs,hc]⟩)
      simp [hit,localValue,hs,hc,atX,h]
    · have h : v.rank ∈ (d.used s).y :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hv,by simp [hs,hc]⟩)
      simp [hit,localValue,hs,hc,atX,((paths d).split nd).1 _ h]
  · simp [hit,localValue,hs]

theorem paid_X (nd : ((d.used s).x ++ (d.used s).y).Nodup) :
    let f := atX (d.used s).x
    ((d.used s).edges.map (fun e => f e.left+f e.right)).sum = ((d.used s).edges.length:ℤ) := by
  dsimp only [Initial.Placement.used]
  rw [paid_sum _ _ d.legal_steps,List.length_map]
  have eq : d.steps.map (incidenceSum (localValue s (atX (d.used s).x))) =
      d.steps.map (fun e => hit s e.1 + hit s e.2) := by
    apply List.map_congr_left
    intro e he
    obtain ⟨h₁,h₂⟩ := (paths d).points he
    rw [incidenceSum,point_hit d nd h₁,point_hit d nd h₂]
  have len (xs : List Step) :
      (xs.map (fun e => if e.1.side = s then (1:ℤ) else 0)).sum =
      ((xs.filter (fun e => e.1.side == s)).length:ℤ) := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      by_cases h : e.1.side = s <;> simp [h,ih,add_comm]
  have h := step_excess d s
  unfold excess at h
  rw [sub_lists,len] at h
  exact (congrArg List.sum eq).trans (sub_eq_zero.mp h)

theorem degree_X (nd : ((d.used s).x ++ (d.used s).y).Nodup) :
    Opening.balance (atX (d.used s).x) (d.used s).x (d.used s).y (d.used s).marks
      (d.used s).edges = imbalance I.side I.color I.parent s := by
  let v (x : Principal m) : ℕ := if I.rank s x ∈ (d.used s).x then 1 else 0
  have eq : moment I.side I.parent s v = imbalance I.side I.color I.parent s := by
    rw [moment,imbalance,sum_filter]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hs := (mem_filter.mp hx).2
    have hh := point_hit d nd (principal_in d x)
    simp only [localValue,Initial.principal,hs,if_true,hit,true_and] at hh
    have e : (v x:ℤ) = atX (d.used s).x (I.rank s x) := by simp [v,atX]
    rw [e,hh]; split <;> simp
  obtain ⟨x,hx,hx',he⟩ := one_root I.roots I.selected.toDivision s
  have first : I.rank s x = I.base s := by
    rw [Initial.rank,(I.ordered s).zero _ hx',Nat.add_zero]
  have same (y) : (v y:ℤ) = atX (d.used s).x (I.rank s y) := by simp [v,atX]
  rw [(paths d).degree s,← eq,child_moment I.roots,← add_sum_erase _ _ hx,he]
  simp only [Initial.children,Initial.nodes,he,sum_sub_distrib,same,first]
  ring

theorem ready_balance (s : Bool) (marks : (d.used s).marks.length+1 = 2*I.components s)
    (nd : ((d.used s).x ++ (d.used s).y).Nodup) (used : (d.used s).marks ⊆ (d.used s).x) :
    ((d.used s).x.length:ℤ)-(d.used s).y.length =
      imbalance I.side I.color I.parent s + I.components s - 1 := by
  have he := degree_X d nd
  have hp := paid_X d nd
  dsimp only at hp
  let f := atX (d.used s).x
  unfold Opening.balance at he
  rw [hp,sum_same _ f 1 (fun _ hx => if_pos hx),
    sum_same _ f 0 (fun _ hy => if_neg (((paths d).split nd).1 _ hy)),
    sum_same _ f 1 (fun _ hx => if_pos (used hx)),mul_one,mul_one,mul_zero] at he
  have := ready_components d s marks
  omega

#print axioms ready_components
#print axioms ready_balance

end Cut.Join.Grid.Width
