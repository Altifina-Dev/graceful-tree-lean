import Cut.MixSelectPick

/-!
Extra permissions for groups preserve all tests on the original
draws. A successful group blocks the individual uses of its entries,
so disjointness of chosen objects implies actual disjointness.
-/

namespace Cut.MixSelect
open MixMenu Pick MixMark Finset
open scoped Classical
noncomputable section

variable {V R I A G B S J D : Type*}

def project (J D : Type*) (ys : Finset ((I → A) → ℝ)) :=
  ys.image (fun f (x : I ⊕ J → A × D) => f (first x))

theorem project_size (ys : Finset ((I → A) → ℝ)) : (project J D ys).card ≤ ys.card :=
  card_image_le

theorem project_stable {m : ℕ} {ys : Finset ((I → A) → ℝ)} (h : Uniform m ys) :
    Uniform m (project J D ys) := by
  intro F hF
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hF
  rintro (i|j) x y g
  · exact h f hf i (first x) (first y)
      (fun a ne => congrArg Prod.fst (g (.inl a) (fun e => ne (Sum.inl.inj e))))
  have e : first x = first y := funext fun a => congrArg Prod.fst (g (.inl a) Sum.inl_ne_inr)
  simp [e]

variable [Fintype I] [DecidableEq I] [Fintype S] [Fintype G] [Fintype B]
    [Inhabited A] (p : Bundle I A G V B S)

def together : Menu (V ⊕ G) (I ⊕ (G ⊕ B)) (A × Option S) :=
  ⟨p.laws,p.ready,p.checks,p.uses_checks⟩

theorem project_back {ys : Finset ((I → A) → ℝ)} {ε : ℝ} {x : Bundle.State I A G B S}
    (h : Tracks (menus (together p).laws) (project (G ⊕ B) (Option S) ys) ε x) :
    Tracks (menus p.old) ys ε (first x) := by
  intro f hf
  have t := h (fun y => f (first y)) (mem_image_of_mem _ hf)
  rw [← (keep_left p.old p.extra.laws).avg f]
  exact t

variable (P : Rows (V ⊕ G) R) {L : List R} {x : Bundle.State I A G B S}

def physical (e : R) := (P.row e).biUnion p.own

omit [Fintype B] in
theorem use_entry (h : Chosen P (together p) x L) :
    ∀ e ∈ L, e ∈ P.rows ∧ ∀ v ∈ physical p P e, p.accept v (first x) := by
  intro e he
  refine ⟨(h.1 e he).1,?_⟩
  intro v hv
  obtain ⟨u,hu,m⟩ := mem_biUnion.mp hv
  have a : p.ready u x := (h.1 e he).2 u hu
  cases u with
  | inl z =>
    have eq : v = z := mem_singleton.mp m
    exact eq.symm ▸ a.1
  | inr g => exact a.1 v m

omit [Fintype B] in
theorem disjoint_entries (h : Chosen P (together p) x L) :
    L.Pairwise (fun e f => Disjoint (physical p P e) (physical p P f)) := by
  refine h.2.imp_of_mem fun {e f} he hf sep => disjoint_left.mpr ?_
  intro v ve vf
  obtain ⟨i,hi,mi⟩ := mem_biUnion.mp ve
  obtain ⟨j,hj,mj⟩ := mem_biUnion.mp vf
  have ne : i ≠ j := fun eq => disjoint_left.mp sep hi (eq.symm ▸ hj)
  exact disjoint_left.mp (p.compatible ((h.1 e he).2 i hi) ((h.1 f hf).2 j hj) ne) mi mj

#print axioms project_back
#print axioms use_entry
#print axioms disjoint_entries

end
end Cut.MixSelect
