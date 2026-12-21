import Cut.MixOpenPair

/-!
Index each left vertex by the depth assigned to it. In copies
the only new left vertices are the children used to fill gaps.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

theorem row_at {V W : Type*} [Nonempty W] {D : Finset V} {f : V → ℕ}
    (inj : Set.InjOn f D) (v : V → W) :
    ∃ a : ℕ → W, ∀ x ∈ D, a (f x) = v x := by
  have pick (i : ℕ) : ∃ w, ∀ x ∈ D, f x = i → w = v x := by
    by_cases h : i ∈ D.image f
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact ⟨v y,fun _ m e => congrArg v (inj hy m e.symm)⟩
    exact ⟨Classical.arbitrary W,fun _ m e => (h (mem_image.mpr ⟨_,m,e⟩)).elim⟩
  choose a ok using pick
  exact ⟨a,fun x hx => ok _ _ hx rfl⟩

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L X S D : ℕ} {u f : ℕ → ℕ} {r a : ℕ → T.V} {g : T.V → T.V}

theorem Market.extend_sites (s : Market T H C p L X S D u f r) (b : ℕ → T.V) :
    ∃ a : ℕ → T.V, (∀ v ∈ H, a (slot X p v) = v) ∧
      ∀ i ∈ extras L X S u f, a i = b i := by
  letI : Nonempty T.V := ⟨T.R.root⟩
  obtain ⟨z,e⟩ := row_at s.slot_inj id
  refine ⟨fun i => if i ∈ H.image (slot X p) then z i else b i,?_,?_⟩
  · intro v hv
    exact (if_pos (mem_image_of_mem _ hv)).trans (e v hv)
  exact fun _ h => if_neg (disjoint_right.mp s.no_extra h)

theorem Market.left_sites (s : Market T H C p L X S D u f r)
    (keep : ∀ v ∈ H, a (slot X p v) = v) :
    ∀ x ∈ H, ∃ i ∈ lhs L X S u f H p, a i = x ∧ (i : ℤ)-X = p x := by
  intro x hx
  refine ⟨_,mem_union_left _ (mem_image_of_mem (slot X p) hx),keep _ hx,?_⟩
  have := (s.sites.range _ hx).1
  unfold slot
  omega

theorem Market.at_spur (s : Market T H C p L X S D u f r) {i : ℕ}
    (hi : i ∈ indices L S) : spur L i ∈ range S := by
  have := s.scale.head hi
  exact mem_range.mpr (by omega)

theorem Market.chosen (s : Market T H C p L X S D u f r) {i : ℕ}
    (hi : i ∈ range S) : r i ∈ C := s.order.mem ((mem_range.mp hi).trans_le s.stock)

theorem Market.ordered (s : Market T H C p L X S D u f r) : Set.InjOn r (range S) :=
  fun _ m _ n => s.order.inj (range_mono s.stock m) (range_mono s.stock n)

structure CopyRow (T : Tree) (H : Finset T.V) (p : T.V → ℤ)
    (L S : ℕ) (u f : ℕ → ℕ) (r : ℕ → T.V) (g : T.V → T.V) (a : ℕ → T.V) : Prop where
  old : ∀ v ∈ H, a (slot 0 p v) = v
  fill : ∀ h ∈ gaps 0 S u, a (left L h (f h)) = g (r (spur L (f h)))

theorem Market.copy_row (s : Market T H C p L 0 S D u f r) (g : T.V → T.V) :
    ∃ a, CopyRow T H p L S u f r g a := by
  letI : Nonempty T.V := ⟨T.R.root⟩
  obtain ⟨b,w⟩ := row_at s.repairs.labels (fun h => g (r (spur L (f h))))
  obtain ⟨a,e,z⟩ := s.extend_sites b
  refine ⟨a,e,?_⟩
  intro h hh
  exact (z _ (mem_union_right _ (mem_image_of_mem (fun j => left L j (f j)) hh))).trans
    (w _ hh)

theorem copy_cases {i : ℕ} (h : i ∈ lhs L 0 S u f H p) :
    (∃ x ∈ H, slot 0 p x = i) ∨ ∃ j ∈ gaps 0 S u, left L j (f j) = i := by
  rcases mem_union.mp h with m|m
  · exact .inl (mem_image.mp m)
  have e : extras L 0 S u f = targets L 0 S u f := by
    simp [extras,firsts,special,targets]
  rw [e] at m
  exact .inr (mem_image.mp m)

theorem copy_paid {i j : ℕ} (hj : j ∈ range S) :
    (i,j) ∈ paid L 0 S u f ↔ i = u j ∨
      ∃ h ∈ gaps 0 S u, left L h (f h) = i ∧ spur L (f h) = j := by
  have := mem_range.mp hj
  simp [paid,lead,ordinary,special,depths,patch,supply,this,eq_comm]

#print axioms Market.copy_row

end Cut.MixOpen
