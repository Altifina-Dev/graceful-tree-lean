import Cut.BalanceDepthGround
import Cut.BalanceDepthRanks

/-! Removing the placed demands leaves the two strips required by block reversal. -/

namespace Cut.BalanceDepth.Frame

open ScaleHigh Reverse List

variable {V : Type*} {C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C]
  {f : Frame V C} {S : ℤ} {L h j w μ W : ℕ} {b : C → Fin j} {t : V → ℤ}
  {spare : Bool → Bool → List Slot}

omit [DecidableEq C] in
theorem Layout.remove (a : f.Layout S L w W b t) (i e : Bool) :
    ∃ ys, (f.used t (i,e) ++ ys).Perm (ground S W e) := by
  have sub : f.used t (i,e) ⊆ ground S W e := by
    intro x hx
    obtain ⟨r,m,rfl⟩ := mem_map.mp hx
    obtain ⟨hr,eq⟩ := mem_filter.mp m
    obtain ⟨l,g⟩ := a.interior r hr
    refine mem_ground.mpr ⟨l,by omega,?_⟩
    rw [Row.entry_parity a.even,beq_iff_eq.mp eq]
  obtain ⟨z,p,hz⟩ := subperm_iff.mp (subperm_of_subset (a.fresh _) sub)
  obtain ⟨ys,hy⟩ := hz.exists_perm_append
  exact ⟨ys,hy.symm.trans p⟩

private theorem left_over (a : f.Layout S L w W b t) (u : f.Good S L)
    (p : Params S L h j w μ W) (e i : Bool)
    (small : (f.demands (i,e)).length ≤ 2*h)
    (eq : (f.used t (i,e) ++ spare i e).Perm (ground S W e)) :
    InStrip (2*R S) (4*W) (parity e) (spare i e) ∧ (spare i e).Nodup ∧
      Dense (2*R S) (4*W) μ (spare i e) := by
  refine ⟨fun x hx => mem_ground.mp (eq.subset (mem_append_right _ hx)),
    (nodup_append.mp (eq.symm.nodup (ground_nodup _ _ _))).2.1,?_⟩
  intro z lo hi
  have d := ground_dense e (μ/4) z lo hi
  have g := p.wide
  have m := a.compare u p rfl small (z + 2*(↑(μ/4) : ℤ)) z (by omega)
  rw [← rank_perm eq,← rank_perm eq,rank_append,rank_append] at d
  omega

theorem Layout.strip (a : f.Layout S L w W b t) (u : f.Good S L)
    (c : f.Counts h) (p : Params S L h j w μ W)
    (full : ∀ i e, (f.used t (i,e) ++ spare i e).Perm (ground S W e))
    (e : Bool) :
    Strip (2*R S) (4*W) (parity e) μ (spare true e) (spare false e) := by
  have sz := c.small e
  have other := sz
  rw [c.equal e] at other
  obtain ⟨l,k,d⟩ := left_over a u p e true sz (full true e)
  obtain ⟨r,m,n⟩ := left_over a u p e false other (full false e)
  have both := (full true e).trans (full false e).symm
  refine ⟨l,r,k,m,?_,?_,d,n⟩
  · have eq := both.length_eq
    simp only [length_append,used,length_map,c.equal e] at eq
    exact Nat.add_left_cancel eq
  · intro z
    have eq := rank_perm both z
    rw [rank_append,rank_append] at eq
    have x := a.compare u p (c.equal e) sz z z (by omega)
    have y := a.compare u p (c.equal e).symm other z z (by omega)
    omega

theorem Good.free (u : f.Good S L) (c : f.Counts h) (p : Params S L h j w μ W) :
    ∃ (t : V → ℤ) (free : Bool → Bool → List Slot),
      (∀ x, t x % 2 = 0 ∧ 4*R S < t x ∧ t x < 2*W) ∧
      (∀ i e, (f.used t (i,e) ++ free i e).Perm (ground S W e)) ∧
      ∀ e, Strip (2*R S) (4*W) (parity e) μ (free true e) (free false e) := by
  obtain ⟨b,t,a⟩ := u.place c p
  choose free full using a.remove
  refine ⟨t,free,fun x => ⟨a.even x,a.above x,?_⟩,full,a.strip u c p full⟩
  have m : Row.site x ∈ f.rows := mem_rows.mpr (.inl (mem_singles.mpr (.inl rfl)))
  have hi := (a.interior _ m).2
  rw [Row.site_entry] at hi
  exact hi

#print axioms Good.free

end Cut.BalanceDepth.Frame
