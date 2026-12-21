import Cut.OpeningMoment

/-!
Section 6 before the mergers. The first list and the lower sums each
lose two entries per merger. The Y list loses one. Ordering errors of
every survivor increase by at most the number of deletions, regardless
of which rows the paths use.
-/

namespace Cut.Opening
open List Exchange

private theorem error_shift (xs : List ℕ) (u : ℕ) :
    error u xs ≤ error (u+1) xs + xs.length := by
  induction xs generalizing u with
  | nil => simp [error]
  | cons x xs ih =>
    have := ih (u+1)
    rw [error, error, length_cons]
    omega

private theorem error_sublist {xs ys : List ℕ} (h : xs.Sublist ys) (u d : ℕ)
    (len : ys.length = xs.length + d) : error u xs ≤ error u ys + d*xs.length := by
  induction h generalizing u d with
  | slnil => simp [error]
  | @cons xs ys a hs ih =>
    have hl := hs.length_le
    rw [length_cons] at len
    cases d with
    | zero => omega
    | succ d =>
      have x := ih (u+1) d (by omega)
      have := error_shift xs u
      rw [error, Nat.succ_mul d]
      omega
  | @cons₂ xs ys a _ ih =>
    rw [length_cons, length_cons] at len
    have := ih (u+1) d (by omega)
    rw [error, error, length_cons, Nat.mul_succ]
    omega

theorem error_after {xs ys cut : List ℕ} (h : (cut ++ xs).Perm ys) (u : ℕ) :
    ∃ zs, xs.Perm zs ∧ error u zs ≤ error u ys + cut.length*xs.length := by
  obtain ⟨zs, hp, hs⟩ := exists_perm_sublist (sublist_append_right _ _) h
  have he := h.length_eq
  rw [length_append] at he
  have hl := hp.length_eq
  have k := error_sublist hs u cut.length (by omega)
  rw [hl] at k
  exact ⟨zs,hp.symm,k⟩

theorem holes_after {xs ys cut : List ℕ} (h : (cut ++ xs).Perm ys) (a b : ℕ) :
    holes xs a b ≤ holes ys a b + cut.length := by
  have sub : (Finset.Icc a b \ xs.toFinset) ⊆
      (Finset.Icc a b \ ys.toFinset) ∪ cut.toFinset := by
    intro i hi
    obtain ⟨hi,hx⟩ := Finset.mem_sdiff.mp hi
    rw [Finset.mem_union, Finset.mem_sdiff, mem_toFinset, mem_toFinset]
    by_cases hy : i ∈ ys
    · exact .inr ((mem_append.mp (h.symm.subset hy)).resolve_right
        (fun e => hx (mem_toFinset.mpr e)))
    · exact .inl ⟨hi,hy⟩
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (toFinset_card_le _) _))

/-- The order-independent numerical data on full, unmerged lists.
The upper part already has its final size. All merger sums come from
the lower part. The two sides of the matching may overlap on X. -/
structure Before (N t w q loss k : ℕ) (first y second lower upper : List ℕ) : Prop where
  width : w ≤ t
  excess : 20*q ≤ w
  large : 300 ≤ Nat.sqrt (w*q)
  sparse : 3*loss ≤ Nat.sqrt (w*q)
  radius : w+q+7*Nat.sqrt (w*q) ≤ N
  firstSize : first.length = 2*w+q+2*k
  ySize : y.length = 2*w+q+k
  secondSize : second.length = 2*w+q
  lowerSize : lower.length = 2*w+q+2*k
  upperSize : upper.length = 2*w+q
  firstDistinct : first.Nodup
  yDistinct : y.Nodup
  secondDistinct : second.Nodup
  clean : (lower ++ upper).Nodup
  firstNear : Near N t first
  yNear : Near N (t+w) y
  secondNear : Near N (t+2*w) second
  lowerNear : Near N (t+(t+w)) lower
  upperNear : Near N (t+w+(t+2*w)) upper
  errors : ∃ f g z, first.Perm f ∧ y.Perm g ∧ lower.Perm z ∧
    20*(2*w+q+2*(error (t-w) f + error t g + error (2*t) z + 5*(k*(2*w+q)))) ≤ w*q
  lowerHoles : let d := 2*t+2*w+q; let r := Nat.sqrt (w*q)
    holes lower (d-6*r) (d-5*r) + 2*k ≤ loss
  upperHoles : let d := 2*t+2*w+q; let r := Nat.sqrt (w*q)
    holes upper (d+2*r) (d+7*r) ≤ loss
  origin : 6*Nat.sqrt (w*q) ≤ 2*t+2*w+q

theorem Before.reduce {N t w q loss k : ℕ} {first y second lower upper : List ℕ}
    (h : Before N t w q loss k first y second lower upper)
    {cx cy cz xs ys zs : List ℕ} (hx : (cx ++ xs).Perm first)
    (hy : (cy ++ ys).Perm y) (hz : (cz ++ zs).Perm lower)
    (nx : cx.length = 2*k) (ny : cy.length = k) (nz : cz.length = 2*k) :
    Profile N t w q loss xs ys second zs upper := by
  have lx : xs.length = 2*w+q := by
    have e := hx.length_eq.trans h.firstSize
    rw [length_append, nx] at e
    omega
  have ly : ys.length = 2*w+q := by
    have e := hy.length_eq.trans h.ySize
    rw [length_append, ny] at e
    omega
  have lz : zs.length = 2*w+q := by
    have e := hz.length_eq.trans h.lowerSize
    rw [length_append, nz] at e
    omega
  have clean : (zs ++ upper).Nodup := by
    have e := (hz.symm.append_right upper).nodup h.clean
    rw [append_assoc] at e
    exact e.of_append_right
  have yd := (hy.symm.nodup h.yDistinct).of_append_right
  have yn : Near N (t+w) ys :=
    fun _ hi => h.yNear _ (hy.subset (mem_append_right _ hi))
  refine ⟨h.width,h.excess,lx,h.large,h.sparse,h.radius,
    ⟨(hx.symm.nodup h.firstDistinct).of_append_right,yd,clean.of_append_left,
      lx.trans ly.symm,lx.trans lz.symm,
      fun _ hi => h.firstNear _ (hx.subset (mem_append_right _ hi)), yn,
      fun _ hi => h.lowerNear _ (hz.subset (mem_append_right _ hi))⟩,
    ⟨yd,h.secondDistinct,clean.of_append_right,ly.trans h.secondSize.symm,
      ly.trans h.upperSize.symm,yn,h.secondNear,h.upperNear⟩,clean,?_,?_,h.upperHoles,h.origin⟩
  · obtain ⟨f,g,z,hf,hg,hz',he⟩ := h.errors
    obtain ⟨f',hf',ef⟩ := error_after (hx.trans hf) (t-w)
    obtain ⟨g',hg',eg⟩ := error_after (hy.trans hg) t
    obtain ⟨z',hz'',ez⟩ := error_after (hz.trans hz') (2*t)
    rw [nx,lx,Nat.mul_assoc] at ef
    rw [ny,ly] at eg
    rw [nz,lz,Nat.mul_assoc] at ez
    exact ⟨f',g',z',hf',hg',hz'',by omega⟩
  · intro d r
    have e := holes_after hz (d-6*r) (d-5*r)
    rw [nz] at e
    exact e.trans h.lowerHoles

#print axioms Before.reduce

end Cut.Opening
