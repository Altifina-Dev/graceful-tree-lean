import Cut.JoinSpan

/-!
The degree hypothesis of the span estimate holds for every suppressed
skeleton. Reinserting the cut connection into the two rooted halves
does not change any other adjacency.
-/

namespace Cut.Join

open G57 Finset SimpleGraph

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height : Principal m → ℕ}

theorem shape_degree {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    (R : Rooting (Principal m)) (root : R.root = none)
    (shape : ∀ i, R.parent (some i) = S.shape e i) [DecidableRel R.graph.Adj] :
    ∀ x, R.graph.degree x ≠ 2 := by
  classical
  let f : Principal m ≃ S.chains.Kept :=
    e.optionCongr.trans (Equiv.optionSubtypeNe S.chains.reduced.root)
  have he (x) : f (R.parent x) = S.chains.reduced.parent (f x) := by
    cases x with
    | none =>
      have : R.parent none = none := root ▸ R.fixed
      rw [this]
      exact S.chains.reduced.fixed.symm
    | some i =>
      rw [shape,TreeSkeleton.shape]
      split
      · rename_i h
        change (e (e.symm ⟨_,h⟩)).val = _
        rw [e.apply_symm_apply]
        rfl
      · rename_i h
        exact (not_not.mp h).symm
  have adj (x y) : R.graph.Adj x y ↔ S.tree.Adj (f x) (f y) := by
    rw [R.adj_iff,S.chains.reduced.adj_iff,← he,← he]
    simp
  intro x
  have eq : R.graph.degree x = S.tree.degree (f x) := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply card_bij (fun y _ => f y)
    · intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact (adj _ _).mp hy
    · exact fun _ _ _ _ he => f.injective he
    · intro z hz
      obtain ⟨y,rfl⟩ := f.surjective z
      rw [mem_neighborFinset,← adj] at hz
      exact ⟨y,(mem_neighborFinset _ _ _).mpr hz,rfl⟩
  rw [eq]
  exact S.no_degree_two _

theorem PairRoots.restore (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (R : Rooting (Principal m)) (root : R.root = none)
    (shape : ∀ i, R.parent (some i) = p i) :
    ∃ S : Rooting (Principal m), S.graph = R.graph ∧ S.root = some cut ∧
      ∀ x, S.parent x = if x = p cut then some cut else parent x := by
  have ne : some cut ≠ p cut := fun e => hd.separated (congrArg side e)
  let a := fun x => if x = p cut then some cut else parent x
  let d := fun x => if x = some cut then 0 else height x + 1
  have fix : a (some cut) = some cut := by
    rw [show a (some cut) = parent (some cut) from if_neg ne]
    exact (hr.roots _).mpr (Or.inl rfl)
  have fall (x) (hx : x ≠ some cut) : d (a x) < d x := by
    by_cases h : x = p cut
    · simp [a,d,h,ne.symm]
    have hn : parent x ≠ x := fun he => ((hr.roots _).mp he).elim hx h
    have := hr.fall x hn
    simp only [d,a,if_neg h,if_neg hx]
    split <;> omega
  let S : Rooting (Principal m) := ⟨some cut,a,d,fix,fall⟩
  have edge (i : Fin m) : S.graph.Adj (some i) (p i) := by
    by_cases hc : i = cut
    · subst i
      exact S.adj_iff.mpr ⟨ne,Or.inr (if_pos rfl)⟩
    obtain ⟨hne,he⟩ := hr.edge i hc
    refine S.adj_iff.mpr ⟨hne,?_⟩
    rcases he with he | he
    · have hnx : some i ≠ p cut := by
        intro h
        exact hne (he.symm.trans ((hr.roots _).mpr (Or.inr h))).symm
      exact Or.inl ((if_neg hnx).trans he)
    · have hnx : p i ≠ p cut := by
        intro h
        exact hne (he.symm.trans ((hr.roots _).mpr (Or.inr h)))
      exact Or.inr ((if_neg hnx).trans he)
  have step (x : Principal m) (hx : x ≠ R.root) : S.graph.Adj x (R.parent x) := by
    cases x with
    | none => exact (hx root.symm).elim
    | some i => rw [shape]; exact edge _
  have sub : R.graph ≤ S.graph := by
    intro x y he
    obtain ⟨hn,hs⟩ := R.adj_iff.mp he
    rcases hs with hs | hs
    · exact hs ▸ step x (R.ne_root hn hs)
    · exact hs ▸ (step y (R.ne_root hn.symm hs)).symm
  exact ⟨S,le_antisymm ((isTree_iff_minimal_connected.mp S.isTree).le_of_le R.connected sub)
    sub,rfl,fun _ => rfl⟩

#print axioms shape_degree
#print axioms PairRoots.restore

theorem PairRoots.root_child (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (hm : 3 ≤ m)
    {x : Principal m} (hs : side x = false) (hx : parent x = x) :
    2 ≤ (univ.filter (fun y => parent y = x)).card := by
  by_contra hn
  have one := card_le_one.mp (show (univ.filter (fun y => parent y = x)).card ≤ 1 by omega)
  have he (y) (hy : side y = false) : y = x := by
    induction y using WellFounded.induction (measure height).wf with
    | h y ih =>
      by_cases hp : parent y = y
      · have ht := hs.trans hy.symm
        have hne := hd.separated
        rcases (hr.roots _).mp hx with rfl | rfl <;>
          rcases (hr.roots _).mp hp with rfl | rfl <;>
            first | rfl | exact (hne ht).elim | exact (hne ht.symm).elim
      · have e := ih (parent y) (hr.fall y hp) ((hr.same y).trans hy)
        exact one _ (mem_filter.mpr ⟨mem_univ _,e⟩) _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have upper : (univ.filter (fun v => ¬side v = true)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact (he a (by simpa using ha)).trans (he b (by simpa using hb)).symm
  have total := filter_card_add_filter_neg_card_eq_card (s := univ) (fun v => side v = true)
  rw [card_univ,Fintype.card_option,Fintype.card_fin] at total
  have := hd.small
  omega

theorem PairRoots.nonroot (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (R : Rooting (Principal m)) (root : R.root = none)
    (shape : ∀ i, R.parent (some i) = p i) [DecidableRel R.graph.Adj]
    (noTwo : ∀ x, R.graph.degree x ≠ 2) {x : Principal m}
    (hx : parent x ≠ x) (hb : Grid.branch parent x = true) :
    2 ≤ (univ.filter (fun y => parent y = x)).card := by
  classical
  obtain ⟨S,graph,_,a⟩ := hr.restore hd R root shape
  have left : x ≠ some cut := fun he => hx ((hr.roots x).mpr (Or.inl he))
  have right : x ≠ p cut := fun he => hx ((hr.roots x).mpr (Or.inr he))
  have step : S.parent x = parent x := by rw [a,if_neg right]
  have pre (z) : S.parent z = x ↔ parent z = x := by
    rw [a]
    split
    · rename_i h
      rw [(hr.roots z).mpr (Or.inr h),h]
      simp [left.symm,right.symm]
    · exact Iff.rfl
  by_contra hn
  have one := card_le_one.mp (show (univ.filter (fun y => parent y = x)).card ≤ 1 by omega)
  obtain ⟨y,hy⟩ := of_decide_eq_true hb
  have hyx : y ≠ x := fun he => hx (he ▸ hy)
  have hne : y ≠ parent x := by
    intro he
    have := hr.fall x hx
    have := hr.fall y (fun ey => hyx (ey.symm.trans hy))
    rw [hy,he] at this
    omega
  apply noTwo x
  rw [← card_neighborFinset_eq_degree,card_eq_two]
  refine ⟨y,parent x,hne,?_⟩
  ext z
  rw [mem_neighborFinset,← graph,S.adj_iff,step,pre,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,h|h⟩
    · exact Or.inr h.symm
    · exact Or.inl (one _ (mem_filter.mpr ⟨mem_univ _,h⟩) _ (mem_filter.mpr ⟨mem_univ _,hy⟩))
  · rintro (rfl | rfl)
    · exact ⟨hyx.symm,Or.inr hy⟩
    · exact ⟨hx.symm,Or.inl rfl⟩

theorem PairRoots.broad {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {S : TreeSkeleton T} {e : Fin m ≃ S.chains.Chain}
    (hr : PairRoots (S.shape e) cut side parent height)
    (hd : Division L (S.shape e) q side color cut) (hm : 3 ≤ m) : Grid.broad side parent := by
  classical
  obtain ⟨R,root,shape⟩ := shape_root (S.rooted e)
  intro x hs hb
  by_cases hx : parent x = x
  · exact hr.root_child hd hm hs hx
  · exact hr.nonroot hd R root shape (shape_degree S e R root shape) hx hb

#print axioms PairRoots.broad

/-- Uniform selection, rooting, integer grid and span bound for an
actual suppressed tree at the chosen scale. -/
theorem grid_at_scale {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    {G B N K h : ℕ} (hm : 3 ≤ m) (order : Fintype.card V = N+1)
    (fit : Scale.Fits G B m N h) (hK : K ≤ G*B) :
    ∃ side color cut parent height z,
      Division (S.lengths e) (S.shape e) (K*h) side color cut ∧
      PairRoots (S.shape e) cut side parent height ∧ Coordinates side parent z ∧
      ∀ v unit t, 0 < unit → 512*unit ≤ t → t ≤ 32*unit*m →
        t*t ≤ 524288*unit * Grid.prefixSpan side parent z v unit t := by
  obtain ⟨side,color,cut,hd⟩ := divide_at_scale (S.rooted e) ((S.order_eq e).trans order)
    fit (by omega) hK
  obtain ⟨parent,height,roots⟩ := hd.rooted (S.rooted e)
  obtain ⟨v,hv⟩ := Grid.order_exists roots
  have hb := roots.broad hd hm
  refine ⟨side,color,cut,parent,height,Grid.place side parent v,hd,roots,?_,?_⟩
  · exact ⟨Grid.bounded _ _ _,fun _ hx => Grid.root_zero hv hx,
      fun _ hx => Grid.parent_first roots hv hx,fun _ _ => Grid.positions roots hv hd,
      fun _ _ => Grid.sums roots hv hd⟩
  · exact fun x _ _ => Grid.prefix_bound roots hv hd hb x

#print axioms grid_at_scale

end Cut.Join
