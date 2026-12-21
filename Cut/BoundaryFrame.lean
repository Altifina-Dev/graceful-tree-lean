import Cut.BoundaryRows

/-!
Interface to complementary placement. Every known neighbor must
come from the closed labels. The two size identities count all
vertices and all edges with the zero sentinel, respectively.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth List

variable {V C : Type*} [Fintype V] {f : Frame V C} {S : ℤ} {h : ℕ}
  {xs : List Slot} {ys ds : List ℤ} {rs : List Leaf} {ts : List Task}

structure AttachedTo (f : Frame V C) (S : ℤ) (xs : List Slot) (ts : List Task) : Prop where
  old : ∀ x w, f.old x = some w → w ∈ xs.map (relative S)
  tasks : (attached f (vertices V)).Perm ts

theorem AttachedTo.mem (a : AttachedTo f S xs ts) {x : V} {u : Task}
    (hu : f.task x = some u) : u ∈ ts := by
  apply a.tasks.subset
  exact mem_flatMap.mpr ⟨x,mem_vertices x,by simp [hu]⟩

theorem AttachedTo.size (a : AttachedTo f S xs ts) : ts.length ≤ Fintype.card V := by
  rw [← a.tasks.length_eq,← vertices_length]
  exact attached_le _ _

theorem Filling.frame_counts (p : Filling S xs ys ds rs ts) (a : AttachedTo f S xs ts)
    (v : xs.length + Fintype.card V = h)
    (q : ys.length + ds.length + ((neighbors f (vertices V)).length + f.edges.length) = h) :
    f.Counts h := by
  have even (x : V) (w : Slot) (m : f.old x = some w) := (p.known w (a.old x w m)).1
  have input (e : Bool) : (f.demands (true,e)).length =
      (if parity e = 0 then Fintype.card V else 0) +
      countGrid (parity e) (requests ts false) := by
    rw [demand_size _ _ even,count_requests_perm _ _ a.tasks,if_pos rfl]
    rfl
  have output (e : Bool) : (f.demands (false,e)).length =
      (if parity e = 0 then (neighbors f (vertices V)).length + f.edges.length else 0) +
      countGrid (parity e) (requests ts true) := by
    rw [demand_size _ _ even,count_requests_perm _ _ a.tasks,if_neg Bool.false_ne_true]
    rfl
  have bound := a.size
  have both (e : Bool) := p.interior v q (by omega) (parity e)
  constructor
  · intro e
    rw [input,output]
    exact (both e).1
  · intro e
    rw [input]
    exact (both e).2

theorem Filling.frame_good [DecidableEq C] (p : Filling S xs ys ds rs ts)
    (a : AttachedTo f S xs ts) {L : ℕ}
    (bound : ∀ c, (Finset.univ.filter (fun x => f.block x = c)).card ≤ L)
    (unique : f.edges.Nodup)
    (inside : ∀ x y, (x,y) ∈ f.edges →
      f.block x = f.block y ∧ f.side x = false ∧ f.side y = true) :
    f.Good S L := by
  refine ⟨bound,unique,inside,fun x w m => p.known w (a.old x w m),
    fun _ _ ht => p.good _ (a.mem ht),?_⟩
  intro x u hu g eq
  exact p.apart (a.mem hu) g (a.old x _ eq)

#print axioms Filling.frame_counts
#print axioms Filling.frame_good

end Cut.Boundary
