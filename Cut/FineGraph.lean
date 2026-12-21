import Cut.FineGraphTotal
import Cut.FineGraphEdges

/-!
Refined transfer from the chain lists to the original graph. As in
CountCast, a member of the family is counted by its unordered edge
set. The labeling of this member also realizes the proper coloring,
the matching of the short exceptional lengths, and the per-chain
equalities.
-/

namespace Cut.Count

open List G57 Join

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

variable {m : ℕ} {L : ChainLengths m} {p : SkeletonShape m} {N c r : ℕ}
    {tip : Option (Fin m) → ℕ} {w : Fin m → List Edge}

private theorem values (h : Words L p N c r tip w) :
    ∃ (f : L.Position ≃ Fin (N+1)) (d : L.Slot ≃ Fin N),
      (∀ a, (f a).val = h.value a) ∧
      (∀ z, (((f (some z)).val : ℤ) - (f (L.next p z)).val).natAbs = (d z).val + 1) ∧
      Cut.count L p f c = r := by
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
  refine ⟨f,d,hf,?_,?_⟩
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
    unfold Cut.count
    refine Eq.trans (congrArg Finset.card ?_) he
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,missed,
      decide_eq_true_eq,broken,hf,h.next_value]
    rfl

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)

private def names : (S.lengths e).Position → Option (Fin m)
  | none => none
  | some z => some z.1

private theorem to_class (hN : Fintype.card V = N+1)
    (h : Words (S.lengths e) (S.shape e) N c r tip w)
    (lengths : ((((finRange m).flatMap w).filter (missed c)).map gap).Perm
      ((range r).map Nat.succ))
    (matching : ((((finRange m).flatMap w).filter (missed c)).flatMap fun e => [e.1,e.2]).Nodup)
    (bal : ∀ i, balance c (w i) = 0) :
    {a | ∃ b ∈ (finRange m).flatMap w, s(b.1,b.2) = a} ∈
      classes T (fun f => fixes T c (fun x => tip (names S e ((S.vertices e).symm x))) r f ∧
        FineLabel T f c r) := by
  classical
  obtain ⟨f,d,hf,hd,hr⟩ := values h
  let g : Label V := ((S.vertices e).symm.trans f).trans (finCongr hN.symm)
  let b := ((S.edges e).symm.trans d).trans (finCongr
    (show N = Fintype.card V - 1 by omega))
  have val (z : (S.lengths e).Position) : (g (S.vertices e z)).val = (f z).val := by
    change (f ((S.vertices e).symm (S.vertices e z))).val = _
    rw [Equiv.symm_apply_apply]
  have H (t : T.edgeSet) : edgeLength g t.val = (b t).val + 1 := by
    obtain ⟨z,rfl⟩ := (S.edges e).surjective t
    rw [S.edges_apply e,edgeLength_mk,val,val]
    have he : (b (S.edges e z)).val = (d z).val := by
      change (d ((S.edges e).symm (S.edges e z))).val = _
      rw [Equiv.symm_apply_apply]
    rw [he]
    exact hd z
  have codeEq : code T g = {a | ∃ b ∈ (finRange m).flatMap w, s(b.1,b.2) = a} := by
    have eq (z : (S.lengths e).Slot) :
        Sym2.map (fun x => (g x).val) (S.edges e z).val =
        s((h.edge z).1,(h.edge z).2) := by
      rw [S.edges_apply e,Sym2.map_pair_eq,val,val,hf,hf,h.next_value]
      rfl
    ext t
    change t ∈ code T g ↔ ∃ b ∈ (finRange m).flatMap w, s(b.1,b.2) = t
    rw [← h.edge_list]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨z,hz⟩ := (S.edges e).surjective ⟨u,hu⟩
      have hh : (S.edges e z).val = u := congrArg Subtype.val hz
      exact ⟨_,mem_map.mpr ⟨z,all_slots _ _,rfl⟩,hh ▸ (eq z).symm⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨z,_,rfl⟩ := mem_map.mp hu
      exact ⟨_,(S.edges e z).property,eq z⟩
  have vals (z) : (g (S.vertices e z)).val = h.value z := (val z).trans (hf z)
  obtain ⟨hl,hm⟩ := graph_exceptions codeEq h.paid lengths matching
  have fine : FineLabel T g c r :=
    ⟨hl,hm,chainColor S e tip c,chainColor_proper S e h bal,chainColor_principal S e h vals,
      total_vertex_counts S e h vals bal,m,S,e,fun i =>
        ⟨chain_exception_counts S e h vals bal i,chain_vertex_counts S e h vals bal i⟩⟩
  refine (mem_classes T).mpr ⟨g,⟨⟨b,fun x y hxy =>
    H ⟨s(x,y), T.mem_edgeSet.mpr hxy⟩⟩,⟨by have := h.cut; omega,?_,?_⟩,fine⟩,codeEq⟩
  · rw [← count_eq S e,← hr]
    unfold Cut.count
    congr 1
    ext z
    simp only [Finset.mem_filter,broken,Equiv.trans_apply,val]
  · intro x hx
    obtain ⟨z,rfl⟩ := (S.vertices e).surjective x
    simp only [Equiv.symm_apply_apply,val,hf]
    suffices he : z = (S.lengths e).tip (names S e z) by
      exact (congrArg h.value he).trans (h.tip_value _)
    rcases z with _ | ⟨i,k⟩
    · rfl
    · by_cases hk : k.val = 0
      · have hk' : k = ⟨0,(S.lengths e).pos i⟩ := Fin.ext hk
        subst k
        rfl
      · exact (hx (S.interior_degree (e i) (Nat.pos_of_ne_zero hk) k.isLt)).elim

theorem fine_family {M : ℕ} (hN : Fintype.card V = N+1)
    (h : FineFamily (S.lengths e) (S.shape e) N r M) :
    ∃ j g, M ≤ fine_pinned T j g r := by
  classical
  obtain ⟨j,t,w,hw,inj⟩ := h
  let A (i : Fin M) : Set (Sym2 ℕ) := {a | ∃ b ∈ (finRange m).flatMap (w i), s(b.1,b.2) = a}
  have hi : Function.Injective A := by
    intro i i' he
    apply inj
    intro a ha
    have mem : s(a.1,a.2) ∈ A i := ⟨a,ha,rfl⟩
    rw [he] at mem
    exact (show ∃ b ∈ (finRange m).flatMap (w i'), s(b.1,b.2) = s(a.1,a.2) from mem).imp
      fun _ hh => ⟨hh.1,hh.2.symm⟩
  refine ⟨j,fun x => t (names S e ((S.vertices e).symm x)),?_⟩
  have sub : Finset.univ.image A ⊆ classes T
      (fun f => fixes T j (fun x => t (names S e ((S.vertices e).symm x))) r f ∧
        FineLabel T f j r) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact to_class S e hN (hw i).1 (hw i).2.1 (hw i).2.2.1 (hw i).2.2.2
  simpa only [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card sub

#print axioms fine_family

end Cut.Count
