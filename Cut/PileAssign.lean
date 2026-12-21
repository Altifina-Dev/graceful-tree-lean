import Cut.PileCore
import Cut.TwinBlock

/-!
The root contributes a zero length. Thus the same vertex list indexes
labels and lengths, both before and after the deleted leaves return.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List Twin
variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {K : Finset V}

def dist (R : Rooting V) (F : V → ℕ) (v : V) := Nat.dist (F v) (F (R.parent v))

private theorem inj {F : V → ℕ}
    (h : (univ.toList.map F).Perm (List.range (Fintype.card V))) : Function.Injective F := by
  intro x y he
  exact (nodup_map_iff_inj_on univ.nodup_toList).mp (h.symm.nodup nodup_range)
    x (by simp) y (by simp) he

theorem graceful_of_lists (R : Rooting V) (F : V → ℕ)
    (vert : (univ.toList.map F).Perm (List.range (Fintype.card V)))
    (edge : (univ.toList.map (dist R F)).Perm (List.range (Fintype.card V))) :
    Graceful R.graph := by
  let f (x : V) : Fin (Fintype.card V) :=
    ⟨F x,List.mem_range.mp (vert.mem_iff.mp (List.mem_map.mpr ⟨x,by simp,rfl⟩))⟩
  have bi : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h => inj vert (congrArg Fin.val h),by simp⟩
  let g : Label V := Equiv.ofBijective f bi
  refine ⟨g, realizes_of_differences R.isTree g ?_⟩
  have idx (x y : V) (h : R.graph.Adj x y) :
      ∃ i, s(x,y) = s(i,R.parent i) ∧ (((g x).val : ℤ) - (g y).val).natAbs = dist R F i := by
    change ∃ i, _ ∧ ((F x : ℤ) - F y).natAbs = _
    rcases (R.adj_iff.mp h).2 with e|e
    · refine ⟨x,by rw [e],?_⟩
      unfold dist Nat.dist
      rw [e]
      omega
    · refine ⟨y,by rw [e,Sym2.eq_swap],?_⟩
      unfold dist Nat.dist
      rw [e]
      omega
  intro x y u v a b h
  obtain ⟨i,ei,fi⟩ := idx x y a
  obtain ⟨j,ej,fj⟩ := idx u v b
  rw [ei,ej,inj edge (fi.symm.trans (h.trans fj))]

omit [Fintype V] in
theorem distribute (p : V → ℕ) {xs : List V} (nd : xs.Nodup) {rs : List Row}
    (fits : (rs.map Row.p).Perm (xs.map p)) :
    ∃ g : V → ℕ, (xs.map g).Perm (rs.map Row.x) ∧
      (xs.map fun v => Nat.dist (g v) (p v)).Perm (rs.map Row.pay) := by
  classical
  induction xs generalizing rs with
  | nil =>
    have : rs = [] := by simpa using fits.length_eq
    exact ⟨fun _ => 0, by simp [this]⟩
  | cons v xs ih =>
    obtain ⟨r,hr,hp⟩ := List.mem_map.mp (fits.mem_iff.mpr (by simp : p v ∈ _))
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hr
    have e : (a ++ r :: b).Perm (r :: (a ++ b)) := perm_middle
    have fit := (e.map Row.p).symm.trans fits
    rw [List.map_cons,hp,List.map_cons] at fit
    obtain ⟨hv,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨g,hg,hc⟩ := ih hn (List.Perm.cons_inv fit)
    let G (x : V) := if x = v then r.x else g x
    have rest (x) (hx : x ∈ xs) : G x = g x :=
      if_neg (by rintro rfl; exact hv hx)
    have first : G v = r.x := if_pos rfl
    refine ⟨G, ?_, ?_⟩
    · apply Perm.trans _ (e.map Row.x).symm
      rw [List.map_cons,first,List.map_congr_left rest,List.map_cons]
      exact hg.cons _
    · apply Perm.trans _ (e.map Row.pay).symm
      rw [List.map_cons,first,List.map_congr_left (show ∀ x ∈ xs,
        Nat.dist (G x) (p x) = Nat.dist (g x) (p x) from fun x h => by rw [rest x h]),
        List.map_cons]
      have h : Nat.dist r.x (p v) = r.pay := by rw [← hp, Nat.dist_comm]; rfl
      rw [h]
      exact hc.cons _

end Cut.Piles
