import Cut.Joining
import Cut.Indexed

/-!
From lists of oriented labeled edges to the indexed subdivision.
Each edge has a slot corresponding to its first vertex, as all chains
are directed towards the root. The root is listed separately.
-/

namespace Cut.Join

open List G57

abbrev Edge := ℕ × ℕ

/-- Continuity of a walk, including both endpoints. -/
def Walk (x y : ℕ) (es : List Edge) : Prop :=
  x :: es.map Prod.snd = es.map Prod.fst ++ [y]

def reflect (es : List Edge) := es.reverse.map Prod.swap

def gap (e : Edge) := ((e.1 : ℤ) - e.2).natAbs

def missed (c : ℕ) (e : Edge) : Bool := decide (e.1 ≤ c ↔ e.2 ≤ c)

variable {x y z : ℕ} {es fs : List Edge}

theorem Walk.empty (x : ℕ) : Walk x x [] := rfl
theorem Walk.one (x y : ℕ) : Walk x y [(x,y)] := rfl

theorem Walk.append (h : Walk x y es) (g : Walk y z fs) : Walk x z (es ++ fs) := by
  unfold Walk at *
  rw [map_append, map_append, ← cons_append, h, append_assoc, singleton_append, g, append_assoc]

theorem Walk.reflect (h : Walk x y es) : Walk y x (Join.reflect es) := by
  have he := congrArg List.reverse h.symm
  simp only [Walk, Join.reflect, map_map, Function.comp_def, Prod.fst_swap, Prod.snd_swap,
    reverse_append, reverse_cons, map_reverse] at he ⊢
  exact he

theorem Walk.first (h : Walk x y es) (hn : 0 < es.length) : es[0].1 = x := by
  have he : 0 < (es.map Prod.fst).length := by simpa
  have h' := congrArg (fun l : List ℕ => l[0]?) h
  change (x :: es.map Prod.snd)[0]? = (es.map Prod.fst ++ [y])[0]? at h'
  rw [getElem?_eq_getElem (by simp),getElem?_eq_getElem (by simp),
    getElem_cons_zero,getElem_append_left he,getElem_map] at h'
  exact (Option.some.inj h').symm

theorem Walk.at_edge (h : Walk x y es) {i : ℕ} (hi : i < es.length) :
    es[i].2 = if ht : i + 1 < es.length then es[i+1].1 else y := by
  have h' := congrArg (fun l : List ℕ => l[i+1]?) h
  change (x :: es.map Prod.snd)[i+1]? = (es.map Prod.fst ++ [y])[i+1]? at h'
  rw [getElem?_eq_getElem (by simp [hi]),getElem?_eq_getElem (by simp [hi]),
    getElem_cons_succ,getElem_map] at h'
  split
  · rename_i ht
    rw [getElem_append_left (by simpa),getElem_map] at h'
    exact Option.some.inj h'
  · rename_i ht
    have hn : i + 1 = es.length := by omega
    rw [getElem_append_right (by simp [hn])] at h'
    simpa [hn] using h'

theorem gap_swap (e : Edge) : gap e.swap = gap e := by
  simp only [gap, Prod.fst_swap,Prod.snd_swap]
  omega

theorem missed_swap (c : ℕ) (e : Edge) : missed c e.swap = missed c e := by
  simp only [missed, Prod.fst_swap,Prod.snd_swap,iff_comm]

theorem reflect_gap (es : List Edge) : ((reflect es).map gap).Perm (es.map gap) := by
  simpa only [reflect, map_map, Function.comp_def, gap_swap] using (List.reverse_perm es).map gap

theorem reflect_missed (es : List Edge) (c : ℕ) :
    ((reflect es).filter (missed c)).length = (es.filter (missed c)).length := by
  unfold reflect
  rw [filter_map, length_map]
  simpa only [Function.comp_def, missed_swap] using
    ((List.reverse_perm es).filter (missed c)).length_eq

private theorem from_list {α : Type} {l : List α} {n : ℕ} {f : α → ℕ}
    (all : ∀ x, x ∈ l) (perm : (l.map f).Perm (range n)) :
    ∃ e : α ≃ Fin n, ∀ x, (e x).val = f x := by
  let g : α → Fin n := fun x => ⟨f x,mem_range.mp (perm.subset (mem_map.mpr ⟨_,all x,rfl⟩))⟩
  have inj : Function.Injective g := fun x y h =>
    inj_on_of_nodup_map (perm.symm.nodup nodup_range) (all x) (all y) (congrArg Fin.val h)
  have sur : Function.Surjective g := by
    intro i
    obtain ⟨x, _, he⟩ := mem_map.mp (perm.symm.subset (mem_range.mpr i.isLt))
    exact ⟨x,Fin.ext he⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,fun _ => rfl⟩

variable {m : ℕ} (L : ChainLengths m)

def slots : List L.Slot :=
  (finRange m).flatMap (fun i => (finRange (L.len i)).map (fun k => ⟨i,k⟩))

theorem all_slots (q : L.Slot) : q ∈ slots L := by
  obtain ⟨i,k⟩ := q
  exact mem_flatMap.mpr ⟨i,mem_finRange _,mem_map.mpr ⟨k,mem_finRange _,rfl⟩⟩

def positions : List L.Position := none :: (slots L).map some

theorem all_positions (q : L.Position) : q ∈ positions L := by
  cases q with
  | none => exact mem_cons_self ..
  | some z => exact mem_cons_of_mem _ (mem_map.mpr ⟨z,all_slots _ _,rfl⟩)

/-- The lists contain all consecutive edges including the final one
to the parent of the chain. -/
structure Words (p : SkeletonShape m) (N c r : ℕ) (tip : Option (Fin m) → ℕ)
    (w : Fin m → List Edge) : Prop where
  size : ∀ i, (w i).length = L.len i
  walk : ∀ i, Walk (tip (some i)) (tip (p i)) (w i)
  labels : (tip none :: ((finRange m).flatMap w).map Prod.fst).Perm (range (N + 1))
  paid : (((finRange m).flatMap w).map gap).Perm ((range N).map Nat.succ)
  cut : c < N
  exceptions : (((finRange m).flatMap w).filter (missed c)).length = r

namespace Words

variable {L} {p : SkeletonShape m} {N c r : ℕ} {tip : Option (Fin m) → ℕ}
    {w : Fin m → List Edge} (h : Words L p N c r tip w)

def edge (z : L.Slot) : Edge :=
  (w z.1)[z.2.val]'(by rw [h.size]; exact z.2.isLt)

def value : L.Position → ℕ
  | none => tip none
  | some z => (h.edge z).1

theorem edge_list : (slots L).map h.edge = (finRange m).flatMap w := by
  rw [slots,map_flatMap]
  apply flatMap_congr
  intro i _
  rw [map_map]
  refine ext_getElem (by rw [length_map,length_finRange,h.size]) ?_
  intro j _ hj
  rw [getElem_map,getElem_finRange]
  rfl

theorem tip_value (i : Option (Fin m)) : h.value (L.tip i) = tip i := by
  cases i with
  | none => rfl
  | some i =>
    have hn : 0 < (w i).length := by rw [h.size]; exact L.pos i
    exact (h.walk i).first hn

theorem next_value (z : L.Slot) : h.value (L.next p z) = (h.edge z).2 := by
  obtain ⟨i,k⟩ := z
  have hk : k.val < (w i).length := by rw [h.size]; exact k.isLt
  have ht := (h.walk i).at_edge hk
  rw [ChainLengths.next]
  split
  · rename_i hl
    rw [dif_pos (by rwa [h.size])] at ht
    exact ht.symm
  · rename_i hl
    rw [dif_neg (by rwa [h.size])] at ht
    rw [h.tip_value]
    exact ht.symm

theorem indexed (h : Words L p N c r tip w) : Indexed L p (N+1) r := by
  classical
  have hv : ((positions L).map h.value).Perm (range (N+1)) := by
    have ht := h.labels
    rw [← h.edge_list] at ht
    rw [positions,map_cons,map_map]
    rw [map_map] at ht
    exact ht
  obtain ⟨f,hf⟩ := from_list (all_positions L) hv
  have paid : ((slots L).map (fun z => gap (h.edge z))).Perm ((range N).map Nat.succ) := by
    change ((slots L).map (gap ∘ h.edge)).Perm _
    rw [← map_map,h.edge_list]
    exact h.paid
  have hz : ((slots L).map (fun z => gap (h.edge z) - 1)).Perm (range N) := by
    have h' := paid.map (· - 1)
    rw [map_map,map_map] at h'
    exact h'.trans (Perm.of_eq (map_id (range N)))
  obtain ⟨d,hd⟩ := from_list (all_slots L) hz
  refine ⟨f,d,c,?_,by have := h.cut; omega,?_⟩
  · intro z
    have he := paid.subset (mem_map.mpr ⟨z,all_slots _ _,rfl⟩)
    obtain ⟨i,_,hi⟩ := mem_map.mp he
    rw [hf,hf,h.next_value]
    change gap (h.edge z) = (d z).val + 1
    rw [hd]
    omega
  · have all : (slots L).toFinset = Finset.univ := by
      ext z
      simp [all_slots]
    have hn := Nodup.of_map _ (hz.symm.nodup nodup_range)
    have he := h.exceptions
    rw [← h.edge_list, filter_map, length_map,
      ← toFinset_card_of_nodup (hn.filter _),toFinset_filter,all] at he
    unfold count
    refine Eq.trans (congrArg Finset.card ?_) he
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,missed,
      decide_eq_true_eq,broken,hf,h.next_value]
    rfl

end Words

#print axioms Words.indexed

end Cut.Join
