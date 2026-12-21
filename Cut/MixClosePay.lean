import Cut.MixCloseQuotes

/-!
Numerical consistency for all live vertices and paid edges,
including pairs in different components.
-/

namespace Cut.MixClose.Picks
open MixRepair Finset
open MixWeight (Result Edge retained)
open scoped Classical
noncomputable section

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path zero : Bool}
    {P : MixWeight.Plan V J C W path} {t : Picks P} {M : ℕ} {marked : Finset Asset}
    {x y : V} {g f : Edge V} {w : W}

theorem mobile (m : Edge.mobile x y ∈ P.s) :
    t.Paid (.mobile x y) ↔ t.Live x ∧ t.Live y := by
  have eq := (P.regular.valid _ m).2.1
  simp only [Paid,m,Edge.left,MixWeight.Windows.Paid,Live,← eq]
  tauto

theorem contact {b : ℤ} (m : Edge.contact x b ∈ P.s) :
    t.Paid (.contact x b) ↔ t.Live x := by
  simp only [Paid,m,true_and]
  rfl

theorem local_read (t : Picks P) (m : g ∈ P.s) :
    g.read t.label = g.read (t.data (P.L.comp g.left)).label := by
  cases g with
  | contact x b => rfl
  | mobile x y =>
    simp only [Edge.read,label,Edge.left,← (P.regular.valid _ m).2.1]

theorem Valid.vertex (a : t.Valid M zero marked) (h : t.Live x) :
    0 ≤ t.label x ∧ t.label x ≤ M ∧ t.label x ∉ P.fixed.labels ∧
      Asset.label (t.label x) ∉ marked := by
  obtain ⟨m,out⟩ := (a.legal _ h.1).vertex x h.2
  obtain ⟨lo,hi⟩ := MixWeight.mem_ranks.mp m
  rw [a.range] at hi
  exact ⟨lo,by unfold label; omega,out,(a.vertices h).free (a.admit _ h.1) a.safe⟩

theorem Valid.payment (a : t.Valid M zero marked) (h : t.Paid g) :
    1 ≤ g.read t.label ∧ g.read t.label ≤ M ∧ g.read t.label ∉ P.fixed.bills ∧
      Asset.length (g.read t.label) ∉ marked := by
  rw [t.local_read h.1]
  obtain ⟨lo,hi,out⟩ := (a.legal _ h.2.1).length g h.1 h.2.2
  rw [a.range] at hi
  exact ⟨lo,by omega,out,(a.edges h).free (a.admit _ h.2.1) a.safe⟩

theorem Valid.injective (a : t.Valid M zero marked) (hx : t.Live x) (hy : t.Live y)
    (e : t.label x = t.label y) : x = y := by
  by_cases same : P.L.comp x = P.L.comp y
  · have vy := hy.2
    rw [← same] at vy
    unfold label at e
    rw [← same] at e
    exact P.vertex_inj (a.screen _ hx.1) (P.mem_block.mpr rfl) (P.mem_block.mpr same.symm)
      hx.2 vy e
  have s := a.vertices hx
  rw [e] at s
  exact (s.shared (a.vertices hy) (a.admit _ hx.1) (a.admit _ hy.1) a.safe
    (a.apart _ hx.1 _ hy.1 same)).elim

theorem Valid.distinct (a : t.Valid M zero marked) (hg : t.Paid g) (hf : t.Paid f)
    (e : g.read t.label = f.read t.label) : g = f := by
  rw [t.local_read hg.1,t.local_read hf.1] at e
  by_cases same : P.L.comp g.left = P.L.comp f.left
  · have vy := hf.2.2
    rw [← same] at vy e
    exact P.edge_inj (a.screen _ hg.2.1) (P.mem_arcs.mpr ⟨hg.1,rfl⟩)
      (P.mem_arcs.mpr ⟨hf.1,same.symm⟩) hg.2.2 vy e
  have s := a.edges hg
  rw [e] at s
  exact (s.shared (a.edges hf) (a.admit _ hg.2.1) (a.admit _ hf.2.1) a.safe
    (a.apart _ hg.2.1 _ hf.2.1 same)).elim

#print axioms Valid.injective
#print axioms Valid.distinct

end
end Cut.MixClose.Picks
