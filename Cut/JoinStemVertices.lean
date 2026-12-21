import Cut.JoinStemRoutes

/-!
Each label inside the two prescribed lists determines its rank, opening
and global color. Walk continuity therefore lifts to rank vertices.
-/

namespace Cut.Join.Grid

open List

variable {k N n₁ n₂ A B : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B} {x y : Vertex}

theorem label_inj (hx : x.fits u) (hy : y.fits u) (he : x.label u = y.label u) : x = y := by
  have hc : x.color.toNat = y.color.toNat := by rw [← shade_label hx,← shade_label hy,he]
  have eq : x.color = y.color :=
    (show ∀ c d : Bool, c.toNat = d.toNat → c = d by decide) _ _ hc
  obtain ⟨s,c,i⟩ := x
  obtain ⟨t,d,j⟩ := y
  change c = d at eq
  subst d
  have := u.dimensions
  have := u.positive
  have := u.left
  cases s <;> cases t <;> cases c <;>
    simp [Vertex.fits,Vertex.label,Layout.X,Layout.Y,Layout.U,Layout.V,Layout.cut] at hx hy he ⊢
  all_goals unfold Layout.width at *; omega

theorem labels_inj {xs ys : List Vertex} (hx : ∀ x ∈ xs, x.fits u)
    (hy : ∀ y ∈ ys, y.fits u) (eq : xs.map (Vertex.label u) = ys.map (Vertex.label u)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      obtain ⟨hx,hxs⟩ := forall_mem_cons.mp hx
      obtain ⟨hy,hys⟩ := forall_mem_cons.mp hy
      obtain ⟨e,es⟩ := cons.inj eq
      rw [label_inj hx hy e,ih hxs hys es]

theorem walk_vertices {es : List Step} (hx : x.fits u) (hy : y.fits u)
    (hw : Walk (x.label u) (y.label u) (drawSteps u es)) (legal : ∀ e ∈ es, Legal u e) :
    es.map Prod.fst ++ [y] = x :: es.map Prod.snd := by
  apply labels_inj (u := u)
  · intro z hz
    rcases mem_append.mp hz with h | h
    · obtain ⟨e,he,rfl⟩ := mem_map.mp h
      exact (legal e he).start
    · rwa [mem_singleton.mp h]
  · intro z hz
    rcases mem_cons.mp hz with rfl | h
    · exact hx
    · obtain ⟨e,he,rfl⟩ := mem_map.mp h
      exact (legal e he).finish
  · simp only [map_append,map_cons,map_map]
    unfold Walk drawSteps at hw
    rw [map_map,map_map] at hw
    exact hw.symm

#print axioms walk_vertices

end Cut.Join.Grid
