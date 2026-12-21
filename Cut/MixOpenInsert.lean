import Cut.MixOpenGreedy
import Cut.SliceExtend

/-!
Insert one deliberate site, then follow all forced insertions.
The original assignment is preserved throughout.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {L k : ℕ} {H F : Finset T.V} {p q : T.V → ℤ}

theorem old_fee (eq : Set.EqOn q p H) {v : T.V} (hv : v ∈ arcs T.R H) :
    fee T q v = fee T p v := by
  obtain ⟨a,_,b⟩ := mem_arcs.mp hv
  unfold fee
  rw [eq a,eq b]

theorem fee_child {x y : T.V} (a : T.R.graph.Adj x y) :
    fee T p (child T.R x y) = |p x - p y| := by
  unfold fee
  rcases child_choice a with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v]
  rw [u,v,abs_sub_comm]

theorem Grid.add (g : Grid T L H p) (l : 0 < L) (x : T.V) (no : x ∉ H)
    (low : (near T.R H x).card ≤ 2) :
    ∃ q, Set.EqOn q p H ∧ Grid T L (insert x H) q := by
  obtain ⟨z,pos,bd,div,fresh,free,unique⟩ := unused (n := H.card) l
    (H.image p) ((near T.R H x).image p) ((arcs T.R H).image (fee T p))
    card_image_le (card_image_le.trans low)
    (card_image_le.trans (card_le_card (arcs_sub T.R H)))
  let q (v) := if v ∈ H then p v else z
  have eq : Set.EqOn q p H := fun _ h => if_pos h
  have new : q x = z := if_neg no
  refine ⟨q,eq,?_,?_,?_⟩
  · intro y hy
    rw [card_insert_of_notMem no]
    rcases mem_insert.mp hy with rfl|a
    · rw [new]
      exact ⟨pos,bd.trans (mul_le_mul_of_nonneg_right (by omega) (stride_pos l).le),div⟩
    rw [eq a]
    obtain ⟨u,v,w⟩ := g.range _ a
    exact ⟨u,v.trans (mul_le_mul_of_nonneg_right (by omega) (stride_pos l).le),w⟩
  · intro y hy w hw e
    rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hw with rfl|b
    · rfl
    · rw [new,eq b] at e
      exact (fresh (mem_image.mpr ⟨_,b,e.symm⟩)).elim
    · rw [eq a,new] at e
      exact (fresh (mem_image.mpr ⟨_,a,e⟩)).elim
    exact g.labels a b ((eq a).symm.trans (e.trans (eq b)))
  have split (v) (hv : v ∈ arcs T.R (insert x H)) :
      v ∈ arcs T.R H ∨ ∃ y ∈ near T.R H x, child T.R x y = v := by
    have alone : Apart T.R {x} := by
      intro i hi j hj
      rw [mem_singleton.mp hi,mem_singleton.mp hj]
      exact fun a => a.ne rfl
    rw [← union_singleton] at hv
    rcases decompose alone hv with h|⟨u,hu,t⟩
    · exact .inl h
    exact .inr ((mem_singleton.mp hu) ▸ t)
  have pay (y) (hy : y ∈ near T.R H x) :
      fee T q (child T.R x y) = |z-p y| := by
    rw [fee_child (mem_near.mp hy).2,new,eq (mem_near.mp hy).1]
  intro i hi j hj e
  rcases split i hi with a|⟨y,hy,rfl⟩ <;> rcases split j hj with b|⟨u,hu,rfl⟩
  · rw [old_fee eq a,old_fee eq b] at e
    exact g.lengths a b e
  · rw [old_fee eq a,pay u hu] at e
    exact (free _ (mem_image_of_mem _ hu) (mem_image.mpr ⟨_,a,e⟩)).elim
  · rw [pay y hy,old_fee eq b] at e
    exact (free _ (mem_image_of_mem _ hy) (mem_image.mpr ⟨_,b,e.symm⟩)).elim
  rw [pay y hy,pay u hu] at e
  exact congrArg (child T.R x) (g.labels (mem_near.mp hy).1 (mem_near.mp hu).1
    (unique (mem_image_of_mem _ hy) (mem_image_of_mem _ hu) e))

theorem Grid.close (g : Grid T L H p) (l : 0 < L) (a : Steps T.R 1 H F) :
    ∃ q, Set.EqOn q p H ∧ Grid T L F q := by
  induction a with
  | start => exact ⟨_,fun _ _ => rfl,g⟩
  | next path no _ low ih =>
    obtain ⟨q,eq,t⟩ := ih
    obtain ⟨r,e,w⟩ := t.add l _ no low
    exact ⟨r,fun _ h => (e (path.sub h)).trans (eq h),w⟩

#print axioms Grid.close

end Cut.MixOpen
