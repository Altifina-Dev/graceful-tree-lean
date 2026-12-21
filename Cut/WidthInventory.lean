import Cut.WidthDegree

/-!
The degree identity for the actual two lists follows from the
vertex-wise walk equations for the placed chains, stems and auxiliary
paths. Only the short chains have both ends prescribed in advance.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    {d : I.Placement W Q}

structure PathsAt (d : I.Placement W Q) : Prop where
  legal : ∀ e ∈ d.steps, Legal I.u e
  short : ∀ i ∈ I.short, continuous (d.directed i) (I.principal (some i)) (I.principal (p i))
  nonempty : ∀ i ∈ I.short, d.directed i ≠ []
  twig : ∀ j < I.n, ∀ b, continuous (d.twigSteps j b) (I.principal (I.endpoint j b))
    (d.finish (I.side (I.endpoint j b)) (I.endTask j b))
  aux : ∀ i ∈ I.extras, continuous (d.auxSteps i)
    (d.finish true (extra (i,false))) (d.finish true (extra (i,true)))

theorem point_sum (s : Bool) (f : ℕ → ℤ) (vs : List Vertex) :
    (((vs.filter (fun x => x.side == s && x.color == s)).map Vertex.rank).map f).sum +
      (((vs.filter (fun x => x.side == s && x.color != s)).map Vertex.rank).map f).sum =
        (vs.map (localValue s f)).sum := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.side = s <;> by_cases e : x.color = s <;>
      simp only [List.filter_cons,h,e,localValue,List.map_cons,List.sum_cons,
        beq_iff_eq,bne_iff_ne,ne_eq,Bool.and_eq_true,not_true_eq_false,not_false_eq_true,
        and_true,and_false,if_true,if_false] <;> omega

theorem paid_ends {e : Step} (he : Legal I.u e) :
    ((paidEdge e).left = e.1.rank ∧ (paidEdge e).right = e.2.rank) ∨
    ((paidEdge e).left = e.2.rank ∧ (paidEdge e).right = e.1.rank) := by
  unfold paidEdge
  split
  · rename_i h
    have := (he.exception h).2
    rw [Opening.Edge.left,Opening.Edge.right]
    omega
  · split
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem paid_sum (s : Bool) (f : ℕ → ℤ) {xs : List Step} (legal : ∀ e ∈ xs, Legal I.u e) :
    (((xs.filter (fun e => e.1.side == s)).map paidEdge).map
      (fun e => f e.left+f e.right)).sum =
    (xs.map (incidenceSum (localValue s f))).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have ok := legal e (List.mem_cons_self ..)
    have h := ih (fun i hi => legal i (List.mem_cons_of_mem _ hi))
    rw [List.filter_cons,List.map_cons,List.sum_cons,incidenceSum,localValue,localValue,← ok.same]
    by_cases hs : e.1.side = s
    · rw [if_pos (beq_iff_eq.mpr hs),List.map_cons,List.map_cons,List.sum_cons,h,if_pos hs,if_pos hs]
      rcases paid_ends ok with ⟨a,b⟩ | ⟨a,b⟩
      · rw [a,b]
      · rw [a,b,add_comm (f e.2.rank)]
    · rw [if_neg (by simp [hs]),h,if_neg hs,if_neg hs]; omega

variable (a : PathsAt d) (s : Bool) (f : ℕ → ℤ)
include a

theorem short_sum :
    let F := localValue s f
    ((I.short.flatMap d.directed).map (incidenceSum F)).sum =
      2*((I.short.flatMap (fun i => ((d.directed i).map Prod.fst).tail)).map F).sum +
        (I.short.map (inc (F ∘ I.principal) p)).sum := by
  have aux (xs : List (Fin m)) (h : xs ⊆ I.short) :
      let F := localValue s f
      ((xs.flatMap d.directed).map (incidenceSum F)).sum =
        2*((xs.flatMap (fun i => ((d.directed i).map Prod.fst).tail)).map F).sum +
          (xs.map (inc (F ∘ I.principal) p)).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hi := h (List.mem_cons_self ..)
      have := ih (fun _ hx => h (List.mem_cons_of_mem _ hx))
      dsimp only at this ⊢
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      rw [internal (a.short i hi) (a.nonempty i hi)]
      unfold inc at *
      simp only [Function.comp_apply] at *
      omega
  exact aux _ (List.Subset.refl _)

theorem twig_sum :
    let F := localValue s f
    let tips := fun j b => if I.side (I.endpoint j b) = s then [d.endRank s (I.endTask j b)] else []
    ∀ xs : List ℕ, (∀ j ∈ xs, j < I.n) →
      ((xs.flatMap (fun j => d.twigSteps j false ++ d.twigSteps j true)).map
        (incidenceSum F)).sum =
      2*((xs.flatMap (fun j => (d.twigSteps j false).map Prod.snd ++
        (d.twigSteps j true).map Prod.snd)).map F).sum +
      (xs.map (fun j => inc (F ∘ I.principal) p (I.name j))).sum -
      ((xs.flatMap (fun j => tips j false ++ tips j true)).map f).sum := by
  intro F tips xs h
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨hj,hxs⟩ := List.forall_mem_cons.mp h
    have e (b : Bool) : F (d.finish (I.side (I.endpoint j b)) (I.endTask j b)) =
        ((tips j b).map f).sum := by
      unfold F localValue tips Initial.Placement.finish
      dsimp only
      split
      · rename_i h
        rw [h]; simp
      · rfl
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [(endpoints (a.twig j hj false) F).1,(endpoints (a.twig j hj true) F).1,e,e,ih hxs]
    have eq : inc (F ∘ I.principal) p (I.name j) =
        F (I.principal (I.endpoint j false)) + F (I.principal (I.endpoint j true)) := rfl
    rw [eq]
    omega

theorem aux_sum :
    let F := localValue s f
    ∀ xs : List (Fin m), xs ⊆ I.extras →
      ((xs.flatMap d.auxSteps).map (incidenceSum F)).sum =
      2*((xs.flatMap (fun i => (d.auxSteps i).map Prod.fst ++
        [d.finish true (extra (i,true))])).map F).sum -
      ((if s then xs.flatMap (fun i =>
        [d.endRank true (extra (i,false)),d.endRank true (extra (i,true))]) else []).map f).sum := by
  intro F xs h
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := h (List.mem_cons_self ..)
    have hxs := ih (fun _ hx => h (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil]
    rw [(endpoints (a.aux i hi) F).2,hxs]
    cases s <;> simp only [F,localValue,Initial.Placement.finish,if_true,if_false,
      Bool.true_eq_false,Bool.false_eq_true,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil] <;> omega

#print axioms short_sum
#print axioms twig_sum
#print axioms aux_sum

theorem PathsAt.degree :
    Degree I s (d.used s).x (d.used s).y (d.used s).marks (d.used s).edges := by
  intro φ
  have one := short_sum a s φ
  have two := twig_sum a s φ (List.range I.n) (fun _ hx => List.mem_range.mp hx)
  have three := aux_sum a s φ I.extras (List.Subset.refl _)
  dsimp only at one two three
  let z := localValue s φ ∘ I.principal
  have whole := local_incidence I d.parameters.root s φ
  dsimp only at whole
  have split := sum_split I (inc z p)
  rw [← split,Fintype.sum_option,← sum_fin] at whole
  unfold Opening.balance
  simp only [Initial.Placement.used]
  rw [point_sum,paid_sum s φ a.legal,Initial.Placement.points,Initial.Placement.steps,
    Initial.Placement.markIndices]
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  rw [one,two,three]
  simp only [List.map_map,Function.comp_def,z] at whole ⊢
  linarith only [whole]

#print axioms PathsAt.degree

end Cut.Join.Grid.Width
