import Cut.ManyStock
import Cut.IntervalFinal

/-! A complete high digit plan. The unassigned central digits give
room for the final exact matching. All ordinary digits lie outside
the center. Only a small prescribed number of reserve rows may meet it. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

variable {b h D : ℕ} {R S : List Row}

theorem symmetric_sum {A : Finset ℤ} (s : Symm A) : A.toList.sum = 0 := by
  have p : (A.toList.map Neg.neg).Perm A.toList := by
    refine (List.perm_ext_iff_of_nodup (A.nodup_toList.map neg_injective) A.nodup_toList).mpr ?_
    intro x
    simp only [List.mem_map,mem_toList]
    refine ⟨?_,fun hx => ⟨-x,s _ hx,neg_neg _⟩⟩
    rintro ⟨y,hy,rfl⟩
    exact s _ hy
  have eq := p.sum_eq
  have negsum (l : List ℤ) : (l.map Neg.neg).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  rw [negsum] at eq
  omega

theorem solve {A : Finset ℤ} (p : Exchange.MatchCentered b (b/D))
    (sub : A ⊆ band b) (sym : Symm A) (enough : size b ≤ A.card+b/D) :
    ∃ L, Partial b L ∧ Covers L A := by
  have c : Exchange.Centered b A.toList :=
    ⟨A.nodup_toList,fun _ hx => mem_Icc.mp (sub (mem_toList.mp hx))⟩
  have z := symmetric_sum sym
  obtain ⟨w,wx,wz⟩ := p _ _ _ c c c rfl rfl (by rw [length_toList]; exact enough) (by omega)
  let L := A.toList.map fun x => Row.mk x (w x) (-(x+w x))
  have cols (i) : (L.map (col i)).Perm A.toList := by
    unfold L
    rw [List.map_map]
    rcases col_cases i with rfl | rfl | rfl
    · exact List.Perm.of_eq (List.map_id _)
    · exact wx
    exact wz
  refine ⟨L,⟨fun i => (cols i).symm.nodup A.nodup_toList,fun u hu => ⟨?_,?_⟩⟩,?_⟩
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    unfold Row.Balanced
    dsimp
    omega
  · intro i
    exact sub (mem_toList.mp ((cols i).subset (List.mem_map.mpr ⟨_,hu,rfl⟩)))
  · intro i x
    rw [(cols i).mem_iff,mem_toList]

theorem ordinary_size {A : Finset ℤ} (g : Partial b S) (cover : Covers S A) : S.length = A.card := by
  rw [← List.length_map (f := col 0),← List.toFinset_card_of_nodup (g.1 0)]
  congr 1
  ext x
  rw [List.mem_toFinset,cover 0 x]

structure Grid (b h : ℕ) (R S : List Row) : Prop where
  good : Partial b (R++S)
  outside : ∀ u ∈ S, ∀ c, col c u ∉ band h
  filled : ∀ c x, x ∈ band b → x ∉ band h → x ∈ (R++S).map (col c)
  supply : ∀ n : ℕ, h < n → n ≤ b+1 → ∃ y z : ℤ,
    y + z = (n:ℤ) ∧ |y| < (n:ℤ) ∧ |z| < (n:ℤ) ∧
    Uses R y ∧ Uses R (-y) ∧ Uses R z ∧ Uses R (-z)

theorem grid {E : Finset ℤ} (base : Basis b h E) (p : Exchange.MatchCentered b (b/D))
    (room : size h + 6*E.card ≤ b/D) :
    ∃ R S, Grid b h R S ∧ R.length ≤ 6*E.card ∧
      size b ≤ S.length + (size h + 6*E.card) := by
  obtain ⟨A,R,t⟩ := stock base
  let B := band b \ (band h ∪ A)
  have sym : Symm B := by
    intro x hx
    simp only [B,mem_sdiff,mem_union,mem_band] at hx ⊢
    rw [abs_neg]
    refine ⟨hx.1,fun v => hx.2 (v.imp_right ?_)⟩
    intro k
    simpa using t.symmetric _ k
  have bd : size b ≤ B.card + (size h + 6*E.card) := by
    have := (card_union_le (band h) A).trans (Nat.add_le_add le_rfl t.size)
    rw [band_card] at this
    have less := le_card_sdiff (band h ∪ A) (band b)
    rw [band_card] at less
    unfold size B
    omega
  obtain ⟨S,u,cover⟩ := solve p (show B ⊆ band b from sdiff_subset) sym
    (bd.trans (Nat.add_le_add le_rfl room))
  refine ⟨R,S,⟨partial_join t.good u ?_,?_,?_,?_⟩,
    (ordinary_size t.good t.cover).trans_le t.size,by rwa [ordinary_size u cover]⟩
  · intro i x ha hb
    exact (mem_sdiff.mp ((cover i x).mpr hb)).2 (mem_union_right _ ((t.cover i x).mpr ha))
  · intro a ha i
    have hit := (cover i _).mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact fun m => (mem_sdiff.mp hit).2 (mem_union_left _ m)
  · intro i x hx h'
    rw [List.map_append,List.mem_append,← t.cover,← cover]
    by_cases q : x ∈ A
    · exact .inl q
    exact .inr (mem_sdiff.mpr ⟨hx,fun v => (mem_union.mp v).elim h' q⟩)
  intro n hn nb
  obtain ⟨y,hy,z,hz,eq,ly,lz⟩ := base.2 n hn nb
  have := (base.1 y hy).1
  have := (base.1 z hz).1
  exact ⟨y,z,eq,by rw [abs_lt]; omega,by rw [abs_lt]; omega,(t.supply y hy).1,
    (t.supply y hy).2,(t.supply z hz).1,(t.supply z hz).2⟩

#print axioms grid

end
end Cut.Many
