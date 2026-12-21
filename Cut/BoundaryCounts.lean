import Cut.BoundaryTasks

/-!
Each provisional leaf removes one entry on each list in the same
grid. Closed vertices and closed edges occur on the even grid.
Each task moves the corresponding demand to the opposite list.
-/

namespace Cut.Boundary
open ScaleHigh List

variable {S : ℤ} {xs : List Slot} {ys ds : List ℤ} {rs : List Leaf} {ts : List Task}

theorem count_requests (e : ℤ) (ts : List Task) (b : Bool) :
    countGrid e (requests ts b) ≤ ts.length := by
  refine (length_filter_le _ _).trans ?_
  rw [requests,length_map]
  exact length_filter_le _ _

theorem count_requests_append (e : ℤ) (b : Bool) (ts us : List Task) :
    countGrid e (requests (ts ++ us) b) =
      countGrid e (requests ts b) + countGrid e (requests us b) := by
  rw [requests,filter_append,map_append,count_append]
  rfl

theorem count_requests_perm (e : ℤ) (b : Bool) {us : List Task} (p : ts.Perm us) :
    countGrid e (requests ts b) = countGrid e (requests us b) :=
  count_perm _ ((p.filter _).map _)

theorem Filling.known (f : Filling S xs ys ds rs ts) (w : Slot) (hw : w ∈ xs.map (relative S)) :
    w.depth%2 = 0 ∧ |w.depth| ≤ 2*R S := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  have := f.closed.xs_even x hx
  have := (f.closed.outer _ hx).fit f.large
  have := f.large.room
  simp only [relative]
  rw [abs_le]
  omega

theorem Filling.leaf_grid (f : Filling S xs ys ds rs ts) (e : ℤ) :
    countGrid e (rs.map (takeInput S)) = countGrid e (rs.map (takeOutput S)) := by
  apply count_map
  intro l hl
  have := f.leaf_even _ hl
  simp only [takeInput,takeOutput,relative,long,Leaf.input]
  omega

theorem Filling.balance (f : Filling S xs ys ds rs ts) (e : ℤ) :
    countGrid e (requests ts true) + (if e = 0 then xs.length else 0) =
      countGrid e (requests ts false) + (if e = 0 then ys.length+ds.length else 0) := by
  have labels := count_perm e f.labels
  have lengths := count_perm e f.lengths
  have low (w : Slot) (hw : w ∈ ys.map short) : w.depth%2 = 0 := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    exact f.closed.ys_even j hj
  have high (w : Slot) (hw : w ∈ ds.map (long S)) : w.depth%2 = 0 := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    have := f.closed.realized.even j hj
    simp only [long]
    omega
  rw [count_append,count_append,count_even _ (fun w hw => (f.known w hw).1),
    length_map,f.leaf_grid,grid_balance f.large] at labels
  rw [count_append,count_append,count_append,count_even _ low,count_even _ high,
    length_map,length_map] at lengths
  by_cases eq : e = 0 <;> simp only [eq,↓reduceIte] at labels lengths ⊢ <;> omega

/-- The non-task demands have sizes v and q on the even grid.
Only the requests with boundary endpoint on the other list create
additional interior entries on this list. -/
theorem Filling.interior (f : Filling S xs ys ds rs ts) {v q h : ℕ}
    (vertices : xs.length+v = h) (edges : ys.length+ds.length+q = h)
    (sites : ts.length ≤ h) (e : ℤ) :
    (if e = 0 then v else 0) + countGrid e (requests ts false) =
      (if e = 0 then q else 0) + countGrid e (requests ts true) ∧
    (if e = 0 then v else 0) + countGrid e (requests ts false) ≤ 2*h := by
  have bal := f.balance e
  have size := count_requests e ts false
  by_cases eq : e = 0 <;> simp only [eq,↓reduceIte] at bal size ⊢ <;> omega

#print axioms Filling.interior
#print axioms Filling.known

end Cut.Boundary
