import Cut.BoundaryTree
import Cut.BalanceDepthStrip

/-!
The exterior construction after the closed forest has been chosen.
The frame supplies the remaining vertices and edges, together with
one task per assigned site. The conclusion uses integer labels
and lengths and the exact central intervals for restoration.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth Piles List

variable {V C : Type*} [Fintype V] {f : Frame V C} {S P k : ℤ}
  {n W L h j w : ℕ} {t : V → ℤ}
  {xs ss : List Slot} {ys ds : List ℤ} {rows : List Leaf} {ts : List Task}
  {eligible : ℤ → Prop} {zs : Bool → List Slot} {free : Bool → Bool → List Slot}

theorem layout [DecidableEq V] [DecidableEq C] (good : f.Good S L) (counts : f.Counts h)
    (params : Params S L h j w (mu S).toNat W) :
    ∃ t free, Interior f t S W (ground S W) free := by
  obtain ⟨t,free,range,cover,strips⟩ := good.free counts params
  exact ⟨t,free,range,ground_perm _ _,cover,strips⟩

theorem numerical (plan : Plan S ss rows) (p : Filling S xs ys ds (cancel rows ds) ts)
    (a : AttachedTo f S xs ts) (sp : Space n W P S) (h : Interior f t S W zs free)
    (par : Parents eligible P S ss f t) {labels values : List ℤ}
    (ltree : labels.Perm (treeLabels P S xs t))
    (vtree : values.Perm (treeValues P S ys ds f t)) :
    ∃ ps, Charges eligible (limit S W) ps ∧
      (labels ++ ps.map Prod.snd ++
        (Finset.Icc (4*a0 S+(8*W : ℕ)) (4*a0 S+4*Q0 P S-(8*W : ℕ))).toList).Perm (line n) ∧
      (values ++ ps.map fee ++
        (Finset.Icc ((8*W : ℕ) : ℤ) (4*Q0 P S-(8*W : ℕ))).toList).Perm (line n) := by
  apply exterior plan p a sp h par
  · rw [labels_column p h]
    exact ltree
  · rw [values_column p a h sp]
    exact vtree

theorem assign_layout [DecidableEq V] [DecidableEq C] (plan : Plan S ss rows)
    (c : Closed S xs ys ds) (choice : Chosen k S)
    (small : (xs.length : ℤ) ≤ 3*S) (sites : Finset V)
    (remaining : k ≤ (sites.card : ℤ)+xs.length) (f : Frame V C)
    (old : ∀ x w, f.old x = some w → w ∈ xs.map (relative S))
    (v : xs.length + Fintype.card V = h)
    (q : ys.length + ds.length + ((neighbors f (vertices V)).length + f.edges.length) = h)
    (bound : ∀ c, (Finset.univ.filter (fun x => f.block x = c)).card ≤ L)
    (unique : f.edges.Nodup)
    (inside : ∀ x y, (x,y) ∈ f.edges →
      f.block x = f.block y ∧ f.side x = false ∧ f.side y = true)
    (params : Params S L h j w (mu S).toNat W) :
    ∃ (ts : List Task) (g : V → Option Task) (t : V → ℤ) (free : Bool → Bool → List Slot),
      Filling S xs ys ds (cancel rows ds) ts ∧
      (∀ x u, g x = some u → x ∈ sites) ∧
      AttachedTo {f with task := g} S xs ts ∧
      Interior {f with task := g} t S W (ground S W) free := by
  obtain ⟨ts,p⟩ := fill plan c
  obtain ⟨g,a,hit⟩ := p.attach choice small sites remaining f old
  have good := p.frame_good a bound unique inside
  have counts := p.frame_counts a v q
  obtain ⟨t,free,z⟩ := layout good counts params
  exact ⟨ts,g,t,free,p,hit,a,z⟩

#print axioms assign_layout
#print axioms numerical

end Cut.Boundary
