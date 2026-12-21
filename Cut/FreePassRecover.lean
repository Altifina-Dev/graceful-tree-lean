import Cut.FreePassWords
import Cut.FreePassRun

/-!
Recovery of the free choices from the unordered edge set.

Fix one matching and one of its index sums. Every choice uses this sum
once, and the sum fixes the gap in the global labeling. Gracefulness
therefore identifies the same edge whenever the two labelings have the
same edge set. The two sides of the cut distinguish its endpoints.
-/

namespace Cut.Join

open List Exchange G57

variable {m p A B N j r d t n₁ n₂ : ℕ} {L : ChainLengths m} {shape : SkeletonShape m}
    {tip : Option (Fin m) → ℕ} {w : Fin m → List Edge} {a b : Edge}
    {S : Finset (ℕ → ℕ)} {es fs : List Edge} {X Y : ℕ → ℕ} {c c' : Choices S t}

private theorem gap_eq (h : s(a.1,a.2) = s(b.1,b.2)) : gap a = gap b := by
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> unfold gap <;> omega

theorem Words.unique_drawn (h : Words L shape N j r tip w)
    (ha : Drawn ((finRange m).flatMap w) a) (hb : Drawn ((finRange m).flatMap w) b)
    (hg : gap a = gap b) : s(a.1,a.2) = s(b.1,b.2) := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,hf⟩ := hb
  have hn := h.paid.symm.nodup (nodup_range.map Nat.succ_injective)
  have heq : x = y := inj_on_of_nodup_map hn hx hy
    ((gap_eq he).symm.trans (hg.trans (gap_eq hf)))
  subst y
  exact he.trans hf.symm

/-- Two local edges of equal sum in the same list of global edges
must have the same coordinate on the side indexing the matching. -/
def Detect (es : List Edge) (p A : ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∀ x y x' y', x < (A+1)*p → y < A*p → x' < (A+1)*p → y' < A*p →
    Drawn es (X x,Y y) → Drawn es (X x',Y y') → x+y = x'+y' → y = y'

theorem Words.detect_outer (h : Words L shape N j r tip w) (u : Layout p N n₁ n₂ A B) :
    Detect ((finRange m).flatMap w) p A u.outX u.outY := by
  intro x y x' y' hx hy hx' hy' he he' hs
  have hu := h.unique_drawn he he' (by
    rw [(u.outer_edge _ _ hx hy).1,(u.outer_edge _ _ hx' hy').1,hs])
  have := u.dimensions
  have := u.left
  rw [Nat.succ_mul] at hx hx'
  simp only [Sym2.eq_iff,Layout.outX,Layout.outY] at hu
  unfold Layout.width at *
  omega

theorem Words.detect_inner (h : Words L shape N j r tip w) (u : Layout p N n₁ n₂ A B) :
    Detect ((finRange m).flatMap w) p B u.inY u.inX := by
  intro x y x' y' hx hy hx' hy' he he' hs
  have hu := h.unique_drawn he he' (by
    rw [(u.inner_edge _ _ hx hy).1,(u.inner_edge _ _ hx' hy').1,hs])
  simp only [Sym2.eq_iff,Layout.inY,Layout.inX] at hu
  unfold Layout.width at *
  omega

/-- In a given global list, every specified edge is present at the
coordinates given by the choices and the two side maps. -/
def Recorded (es : List Edge) (p A d : ℕ) (X Y : ℕ → ℕ) (c : Choices S t) : Prop :=
  ∀ (i : Fin t) b n, n < p →
    let e := freeEdge p d i.val b (c i b).val n
    e.1 < (A+1)*p ∧ e.2 < A*p ∧ Drawn es (X e.1,Y e.2)

theorem recorded_of_paths {ps : List Path} (cover : Cover p r A ps)
    (real : Exchange.Realizes p d c ps) (drawn : ∀ e ∈ ps.flatMap Path.edges, Drawn es (X e.1,Y e.2)) :
    Recorded es p A d X Y c := by
  intro i b n hn
  have he := real i b n hn
  have hg := on_grid cover he
  exact ⟨hg.1,hg.2,drawn _ he⟩

theorem Recorded.recover (h : Recorded es p A d X Y c)
    (h' : Recorded fs p A d X Y c') (ok : ∀ f ∈ S, Admissible p r f)
    (sep : ∀ f ∈ S, ∀ g ∈ S, (∀ i < p, f i = g i) → f = g)
    (detect : Detect fs p A X Y) (incl : ∀ e ∈ es, Drawn fs e) : c = c' := by
  funext i b
  apply Subtype.ext
  apply sep _ (c i b).property _ (c' i b).property
  intro n hn
  have hf := ok _ (c i b).property
  have hg := ok _ (c' i b).property
  obtain ⟨n',hn',hs⟩ := mem_map.mp (hg.sums.symm.subset
    (hf.sums.subset (mem_map.mpr ⟨n,mem_range.mpr hn,rfl⟩)))
  obtain ⟨hx,hy,he⟩ := h i b n hn
  obtain ⟨hx',hy',he'⟩ := h' i b n' (mem_range.mp hn')
  have hyEq := detect _ _ _ _ hx hy hx' hy' (he.trans incl) he' (by
    simp only [freeEdge]
    omega)
  simp only [freeEdge] at hyEq
  have : n = n' := by omega
  subst n'
  exact (Nat.add_left_cancel hs).symm

#print axioms Recorded.recover

theorem family_of_recorded (u : Layout p N n₁ n₂ A B)
    (ok : ∀ f ∈ S, Admissible p j f)
    (sep : ∀ f ∈ S, ∀ g ∈ S, (∀ i < p, f i = g i) → f = g)
    {d' t' : ℕ}
    (produce : ∀ c : Choices S t, ∀ c' : Choices S t', ∃ w, Words L shape N u.cut r tip w ∧
      Recorded ((finRange m).flatMap w) p A d u.outX u.outY c ∧
      Recorded ((finRange m).flatMap w) p B d' u.inY u.inX c') :
    WordFamily L shape N r (S.card ^ (2*(t+t'))) := by
  classical
  have hc : Fintype.card (Choices S t × Choices S t') = S.card ^ (2*(t+t')) := by
    rw [Fintype.card_prod]
    simp only [Choices,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
    rw [pow_mul,pow_add]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let out := fun i => produce (e i).1 (e i).2
  let w := fun i => Classical.choose (out i)
  have spec (i) := Classical.choose_spec (out i)
  refine ⟨u.cut,tip,w,fun i => (spec i).1,?_⟩
  intro i i' hi
  apply e.injective
  exact Prod.ext
    ((spec i).2.1.recover (spec i').2.1 ok sep ((spec i').1.detect_outer u) hi)
    ((spec i).2.2.recover (spec i').2.2 ok sep ((spec i').1.detect_inner u) hi)

#print axioms family_of_recorded

end Cut.Join
