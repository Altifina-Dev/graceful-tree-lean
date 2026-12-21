import Cut.MixOpenProtected

/-!
The common parent map determines the ambient degrees, including
the single outside edge of each copy root. A rare even degree
therefore cannot occur anywhere in these copies.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {U C : Finset T.V} {x y : T.V} {k : ℕ}

noncomputable def offspring (p : Fin k × (Fin k → Fin k)) (i : Fin k) :=
  (univ.erase p.1).filter (fun j => p.2 j = i)

def Render (T : Tree) (x : T.V) (p : Fin k × (Fin k → Fin k))
    (e : Fin k ≃ ↥(T.subtree x)) :=
  (e p.1).val = x ∧ ∀ j, j ≠ p.1 → T.R.parent (e j).val = (e (p.2 j)).val

theorem child_under (root : T.R.root ∈ U) (xC : x ∈ T.copies U)
    (hy : T.R.parent y ∈ T.subtree x) : y ∈ T.subtree x := by
  have nr : y ≠ T.R.root := by
    intro e
    rw [e,T.R.fixed] at hy
    exact (T.mem_copies.mp xC).2 _ (T.mem_subtree.mp hy) root
  exact T.mem_subtree.mpr (.step nr (T.mem_subtree.mp hy))

theorem Render.size {p : Fin k × (Fin k → Fin k)} {e : Fin k ≃ ↥(T.subtree x)}
    (_ : Render T x p e) : (T.subtree x).card = k := by
  rw [← Fintype.card_coe,← Fintype.card_congr e,Fintype.card_fin]

theorem Render.degree (root : T.R.root ∈ U) (xC : x ∈ T.copies U)
    {p : Fin k × (Fin k → Fin k)} {e : Fin k ≃ ↥(T.subtree x)}
    (h : Render T x p e) (i : Fin k) :
    T.G.degree (e i).val = (offspring p i).card + 1 := by
  have off : (e i).val ∉ U := (T.mem_copies.mp xC).2 _ (T.mem_subtree.mp (e i).property)
  have nr : (e i).val ≠ T.R.root := fun g => off (g.symm ▸ root)
  let f (j : Fin k) := (e j).val
  have inj : Function.Injective f := fun _ _ g => e.injective (Subtype.ext g)
  have eq : T.down univ (e i).val = (offspring p i).image f := by
    ext y
    rw [T.mem_down,and_iff_right (mem_univ _)]
    constructor
    · intro a
      have m := child_under root xC (y := y) (a.symm ▸ (e i).property)
      obtain ⟨j,r⟩ := e.surjective ⟨y,m⟩
      have b : f j = y := congrArg Subtype.val r
      have nr : j ≠ p.1 := by
        intro u
        have eq : x = y := h.1.symm.trans (u ▸ b)
        have hub := (T.mem_roots.mp (T.mem_copies.mp xC).1).2.2
        rw [eq,a] at hub
        contradiction
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨nr,mem_univ _⟩,inj ?_⟩,b⟩
      exact (h.2 _ nr).symm.trans ((congrArg T.R.parent b).trans a)
    rintro a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨m,r⟩ := mem_filter.mp hj
    exact (h.2 j (mem_erase.mp m).1).trans (congrArg f r)
  rw [T.degree_children nr,eq,card_image_of_injective _ inj]

noncomputable def evens (T : Tree) := univ.filter (fun v => T.G.degree v % 2 = 0)

noncomputable def reserve (T : Tree) (C : Finset T.V) := (C.biUnion T.subtree)ᶜ

theorem mem_reserve {z : T.V} : z ∈ reserve T C ↔ ∀ x ∈ C, ¬ Below T.R x z := by
  rw [reserve,mem_compl,mem_biUnion]
  exact ⟨fun h x hx b => h ⟨x,hx,T.mem_subtree.mpr b⟩,
    fun h ⟨x,hx,b⟩ => h x hx (T.mem_subtree.mp b)⟩

theorem even_off (root : T.R.root ∈ U) (good : C ⊆ T.copies U)
    {p : Fin k × (Fin k → Fin k)} (sh : ∀ x ∈ C, T.shape x p)
    (tiny : (evens T).card < C.card) : evens T ⊆ reserve T C := by
  intro v hv
  apply mem_reserve.mpr
  intro x hx b
  obtain ⟨e,h⟩ := sh x hx
  obtain ⟨i,r⟩ := e.surjective ⟨v,T.mem_subtree.mpr b⟩
  have eq : (e i).val = v := congrArg Subtype.val r
  have yes : ((offspring p i).card + 1) % 2 = 0 := by
    rw [← Render.degree (e := e) root (good hx) h i,eq]
    exact (mem_filter.mp hv).2
  have pick (y : T.V) (hy : y ∈ C) : ∃ w ∈ evens T, Below T.R y w := by
    obtain ⟨f,g⟩ := sh y hy
    refine ⟨(f i).val,mem_filter.mpr ⟨mem_univ _,?_⟩,T.mem_subtree.mp (f i).property⟩
    rw [Render.degree (e := f) root (good hy) g i]
    exact yes
  letI : Nonempty T.V := ⟨x⟩
  choose! f hit under using pick
  apply tiny.not_ge
  apply card_le_card_of_injOn f (fun y hy => hit y hy)
  intro y hy z hz r
  exact T.unique_copy (good hy) (good hz) (under _ hy) (r.symm ▸ under _ hz)

#print axioms Render.degree
#print axioms even_off

end Cut.MixOpen
