import Cut.Twin

/-!
Recovering displaced lengths consumes a prescribed list of leaves at P.
Keep the zero of the root in both columns until the interval step.
-/

namespace Cut.Piles

open List Twin

variable {N P D n : ℕ} {S x y extra req : List ℕ}

theorem extract (h : n ≤ req.count P) : ∃ rest, req.Perm (replicate n P ++ rest) := by
  induction n generalizing req with
  | zero => exact ⟨req,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp
      (count_pos_iff.mp (show 0 < req.count P by omega))
    have move : (a ++ P :: b).Perm (P :: (a ++ b)) := perm_middle
    rw [move.count_eq P, count_cons_self] at h
    obtain ⟨rest,t⟩ := ih (req := a ++ b) (by omega)
    exact ⟨rest,by rw [replicate_succ,cons_append]; exact move.trans (t.cons P)⟩

private theorem close_column {rs : List Row} (k : Row → ℕ)
    (already : (x ++ (extra.map (fun z => Row.mk P z)).map k).Perm (0 :: S))
    (fresh : (rs.map k ++ S).Perm (range' 1 N)) :
    (x ++ (extra.map (fun z => Row.mk P z) ++ rs).map k).Perm (List.range (N+1)) := by
  rw [map_append,← append_assoc]
  apply (already.append_right _).trans
  rw [cons_append,range_eq_range',range'_succ]
  exact ((perm_append_comm.trans fresh).cons 0)

theorem restore (d : 1 ≤ D) (ev : Even P) (lo : P+D ≤ N) (hi : N ≤ P+D+1)
    (wide : 4*D < P) (sd : (x ++ extra).Nodup) (h0 : 0 ∈ x)
    (band : ∀ i ∈ x ++ extra, i ≤ D ∨ (P-D ≤ i ∧ i ≤ P+D))
    (old : (x ++ extra).Perm (y ++ extra.map (Nat.dist P)))
    (used : extra.length ≤ D) (size : req.length + x.length = N+1)
    (left : 21*D ≤ req.count 0) (right : 21*D ≤ req.count P)
    (bounds : ∀ p ∈ req, p ≤ D ∨ (P ≤ p ∧ p ≤ P+D))
    (pairs : ∀ p, p ≠ 0 → p ≠ P → Even (req.count p)) :
    ∃ rs : List Row, (rs.map Row.p).Perm req ∧
      (x ++ rs.map Row.x).Perm (List.range (N+1)) ∧
      (y ++ rs.map Row.pay).Perm (List.range (N+1)) := by
  obtain ⟨a,b,h⟩ := List.mem_iff_append.mp (show 0 ∈ x ++ extra from mem_append_left _ h0)
  let S := a ++ b
  have move : (x ++ extra).Perm (0 :: S) := by rw [h]; exact perm_middle
  obtain ⟨free,nodup⟩ := nodup_cons.mp (move.nodup sd)
  have zone : ∀ i ∈ S, (1 ≤ i ∧ i ≤ D) ∨ (P-D ≤ i ∧ i ≤ P+D) := by
    intro i hi
    have := band i (move.mem_iff.mpr (mem_cons_of_mem _ hi))
    have : i ≠ 0 := by rintro rfl; exact free hi
    omega
  obtain ⟨rest,part⟩ := extract (show extra.length ≤ req.count P by omega)
  have sub : rest ⊆ req := fun _ h => part.mem_iff.mpr (mem_append_right _ h)
  have count (i : ℕ) (ne : i ≠ P) : req.count i = rest.count i := by
    rw [part.count_eq i,count_append,count_replicate]
    simp [Ne.symm ne]
  have pay := part.count_eq P
  simp only [count_append,count_replicate,beq_self_eq_true,if_true] at pay
  have sm : rest.length + S.length = N := by
    have e := move.length_eq
    have r := part.length_eq
    simp only [length_append,length_cons,length_replicate] at e r
    omega
  rw [count 0 (by omega)] at left
  obtain ⟨rs,hp,hx,hy⟩ := Twin.complete d ev lo hi wide nodup zone sm
    (by omega) (by omega) (fun i h => bounds i (sub h)) (fun i hn hP => by
      rw [← count i hP]
      exact pairs _ hn hP)
  refine ⟨extra.map (fun z => Row.mk P z) ++ rs, ?_, ?_, ?_⟩
  · rw [map_append,map_map,Function.comp_def,map_const']
    exact (hp.append_left _).trans part.symm
  · apply close_column _ _ hx
    simpa [Function.comp_def] using move
  · apply close_column _ _ hy
    rw [map_map]
    exact old.symm.trans move

end Cut.Piles
