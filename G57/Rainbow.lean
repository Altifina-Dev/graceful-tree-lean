import G57.Definitions

/-! Section 1. Unordered edge lengths and the two formulations of the labeling problem. -/

namespace G57

open SimpleGraph

variable {V W : Type*}
  {T : SimpleGraph V} {S : SimpleGraph W}

/-- Absolute difference is independent of the order of the endpoints. -/
def edgeLength {n : ℕ} (f : V → Fin n) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => (((f x).val : ℤ) - (f y).val).natAbs,
    fun x y => by dsimp; omega⟩

@[simp] theorem edgeLength_mk {n : ℕ} (f : V → Fin n) (x y : V) :
    edgeLength f s(x,y) = (((f x).val : ℤ) - (f y).val).natAbs := rfl

theorem edgeLength_bounds {n : ℕ} {f : V → Fin n} (hf : Function.Injective f)
    (e : T.edgeSet) : 0 < edgeLength f e.val ∧ edgeLength f e.val < n := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hne : (f x).val ≠ (f y).val := fun h =>
      (T.mem_edgeSet.mp he).ne (hf (Fin.ext h))
    change 0 < (((f x).val : ℤ) - (f y).val).natAbs ∧
      (((f x).val : ℤ) - (f y).val).natAbs < n
    omega

/-- Subtracting one puts all colors in the same finite interval as the edge indices. -/
def lengthIndex {n : ℕ} (T : SimpleGraph V) (f : V → Fin n) (hf : Function.Injective f)
    (e : T.edgeSet) : Fin (n - 1) :=
  ⟨edgeLength f e.val - 1, by have := edgeLength_bounds hf e; omega⟩

theorem lengthIndex_spec {n : ℕ} (f : V → Fin n) (hf : Function.Injective f)
    (e : T.edgeSet) : edgeLength f e.val = (lengthIndex T f hf e).val + 1 :=
  (Nat.sub_add_cancel (edgeLength_bounds hf e).1).symm

theorem lengthIndex_injective {n : ℕ} (f : V → Fin n) (hf : Function.Injective f)
    (hd : ∀ x y u v, T.Adj x y → T.Adj u v →
      (((f x).val : ℤ) - (f y).val).natAbs = (((f u).val : ℤ) - (f v).val).natAbs →
      s(x,y) = s(u,v)) : Function.Injective (lengthIndex T f hf) := by
  intro e e' he
  have heq : edgeLength f e.val = edgeLength f e'.val :=
    (lengthIndex_spec f hf e).trans ((congrArg (fun i => i.val + 1) he).trans
      (lengthIndex_spec f hf e').symm)
  apply Subtype.ext
  clear he
  rcases e with ⟨e, ha⟩
  rcases e' with ⟨e', hb⟩
  induction e using Sym2.ind with
  | _ x y =>
    induction e' using Sym2.ind with
    | _ u v => exact hd x y u v (T.mem_edgeSet.mp ha) (T.mem_edgeSet.mp hb) heq

variable [Fintype V] [Fintype W]

theorem Graceful.rainbow (h : Graceful T) : Rainbow T := by
  obtain ⟨f, d, h⟩ := h
  refine ⟨f, f.injective, ?_⟩
  intro x y u v hxy huv heq
  rw [h x y hxy, h u v huv] at heq
  exact congrArg Subtype.val (d.injective (Fin.ext (Nat.succ.inj heq)))

/-- If all vertices are mutually reachable, distinct positive lengths force n - 1 edges. -/
theorem Rainbow.graceful_of_preconnected (hr : Rainbow T) (hc : T.Preconnected) :
    Graceful T := by
  classical
  obtain ⟨f, hf, hd⟩ := hr
  have fb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
  have hi := lengthIndex_injective f hf hd
  have hc' : Nat.card V ≤ Nat.card T.edgeSet + 1 := by
    rcases isEmpty_or_nonempty V with h | h
    · simp
    · exact (show T.Connected from ⟨hc⟩).card_vert_le_card_edgeSet_add_one
  have hle := Fintype.card_le_of_injective _ hi
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc'
  have he : Fintype.card T.edgeSet = Fintype.card (Fin (Fintype.card V - 1)) := by
    rw [Fintype.card_fin] at hle ⊢
    omega
  have db := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, he⟩
  refine ⟨Equiv.ofBijective f fb, Equiv.ofBijective _ db, ?_⟩
  intro x y hxy
  exact lengthIndex_spec f hf ⟨s(x,y), T.mem_edgeSet.mpr hxy⟩

theorem Rainbow.graceful (hr : Rainbow T) (hc : T.Connected) : Graceful T :=
  hr.graceful_of_preconnected hc.preconnected

theorem rainbow_iff_graceful (ht : T.IsTree) : Rainbow T ↔ Graceful T :=
  ⟨fun h => h.graceful ht.isConnected, Graceful.rainbow⟩

/-- Pull a labeling back through an isomorphism, preserving the color on each edge. -/
theorem Graceful.pullback (h : Graceful S) (e : T ≃g S) : Graceful T := by
  obtain ⟨f, d, hd⟩ := h
  have hcard := e.card_eq.symm
  refine ⟨(e.toEquiv.trans f).trans (finCongr hcard),
    (e.mapEdgeSet.trans d).trans (finCongr (congrArg (· - 1) hcard)), ?_⟩
  intro x y hxy
  exact hd (e x) (e y) (e.map_adj_iff.mpr hxy)

theorem graceful_iso (e : T ≃g S) : Graceful T ↔ Graceful S :=
  ⟨fun h => h.pullback e.symm, fun h => h.pullback e⟩

theorem Rainbow.pullback (h : Rainbow S) (e : T ≃g S) : Rainbow T := by
  obtain ⟨f, hf, hd⟩ := h
  refine ⟨finCongr e.card_eq.symm ∘ f ∘ e, (finCongr _).injective.comp
    (hf.comp e.injective), ?_⟩
  intro x y u v hxy huv heq
  have he := hd (e x) (e y) (e u) (e v) (e.map_adj_iff.mpr hxy) (e.map_adj_iff.mpr huv) heq
  rw [Sym2.eq_iff] at he ⊢
  simpa only [e.injective.eq_iff] using he

theorem rainbow_iso (e : T ≃g S) : Rainbow T ↔ Rainbow S :=
  ⟨fun h => h.pullback e.symm, fun h => h.pullback e⟩

/-! ### Elementary families -/

theorem graceful_of_subsingleton [Subsingleton V] : Graceful T := by
  apply Rainbow.graceful_of_preconnected _ (fun x y => by rw [Subsingleton.elim x y])
  refine ⟨Fintype.equivFin V, (Fintype.equivFin V).injective, ?_⟩
  intro x y _ _ hxy
  exact False.elim (hxy.ne (Subsingleton.elim _ _))

theorem graceful_of_card_le_two (ht : T.IsTree) (hn : Fintype.card V ≤ 2) : Graceful T := by
  let f := Fintype.equivFin V
  apply (rainbow_iff_graceful ht).mp
  refine ⟨f, f.injective, ?_⟩
  intro x y u v hxy huv _
  have hx : (f x).val ≠ (f y).val := fun e => hxy.ne (f.injective (Fin.ext e))
  have hu : (f u).val ≠ (f v).val := fun e => huv.ne (f.injective (Fin.ext e))
  simp only [Sym2.eq_iff, ← f.injective.eq_iff, Fin.ext_iff]
  omega

/-- Assign zero to the center. Each color is then the label of the other endpoint. -/
theorem rainbow_of_star (c : V) (hs : ∀ x y, T.Adj x y → x = c ∨ y = c) :
    Rainbow T := by
  let p := Fintype.equivFin V
  let z : Fin (Fintype.card V) := ⟨0, Nat.zero_lt_of_lt (p c).isLt⟩
  let f := p.trans (Equiv.swap (p c) z)
  have hc : (f c).val = 0 := by simp [f, z]
  refine ⟨f, f.injective, ?_⟩
  intro x y u v hxy huv he
  simp only [Sym2.eq_iff, ← f.injective.eq_iff, Fin.ext_iff]
  rcases hs x y hxy with hx | hy <;> rcases hs u v huv with hu | hv <;>
    subst_vars <;> omega

theorem graceful_star (c : V)
    (hs : ∀ x y, T.Adj x y ↔ (x = c ∨ y = c) ∧ x ≠ y) : Graceful T := by
  apply (rainbow_of_star c (fun x y hxy => ((hs x y).mp hxy).1)).graceful
  refine T.connected_iff_exists_forall_reachable.mpr ⟨c, ?_⟩
  intro x
  by_cases hx : c = x
  · rw [hx]
  · exact ((hs c x).mpr ⟨.inl rfl, hx⟩).reachable

/-- The order 0, n-1, 1, n-2, ... used on a path. -/
def zigzag {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val / 2 else n - 1 - i.val / 2, by split <;> omega⟩

theorem zigzag_injective {n : ℕ} : Function.Injective (@zigzag n) := by
  intro i j h
  have he := congrArg Fin.val h
  change (if i.val % 2 = 0 then i.val / 2 else n - 1 - i.val / 2) =
    (if j.val % 2 = 0 then j.val / 2 else n - 1 - j.val / 2) at he
  apply Fin.ext
  split_ifs at he <;> omega

/-- Each next edge shortens the difference by one. -/
theorem zigzag_length {n : ℕ} {i j : Fin n}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (((zigzag i).val : ℤ) - (zigzag j).val).natAbs = n - max i.val j.val := by
  have hi : (zigzag i).val = (if i.val % 2 = 0 then i.val / 2 else n - 1 - i.val / 2) := rfl
  have hj : (zigzag j).val = (if j.val % 2 = 0 then j.val / 2 else n - 1 - j.val / 2) := rfl
  cases h <;> split_ifs at hi hj <;> omega

/-- A linear order of the vertices with every edge between consecutive positions suffices
for a rainbow labeling, even if some of those edges are absent. -/
theorem rainbow_of_path_order {n : ℕ} (p : V ≃ Fin n)
    (ha : ∀ x y, T.Adj x y →
      (p x).val + 1 = (p y).val ∨ (p y).val + 1 = (p x).val) : Rainbow T := by
  have hn : n = Fintype.card V := by simpa using Fintype.card_congr p.symm
  subst n
  refine ⟨zigzag ∘ p, zigzag_injective.comp p.injective, ?_⟩
  intro x y u v hxy huv he
  have hx := ha x y hxy
  have hu := ha u v huv
  simp only [Function.comp_apply, zigzag_length hx, zigzag_length hu] at he
  simp only [Sym2.eq_iff, ← p.injective.eq_iff, Fin.ext_iff]
  omega

/-- All finite paths, on an arbitrary vertex type, including the empty ordering. -/
theorem graceful_path {n : ℕ} (p : V ≃ Fin n)
    (ha : ∀ x y, T.Adj x y ↔
      (p x).val + 1 = (p y).val ∨ (p y).val + 1 = (p x).val) : Graceful T := by
  apply (rainbow_of_path_order p (fun x y => (ha x y).mp)).graceful_of_preconnected
  intro x y
  have hn : 0 < n := Nat.zero_lt_of_lt (p x).isLt
  have hr (k : ℕ) (hk : k < n) :
      T.Reachable (p.symm ⟨0, hn⟩) (p.symm ⟨k, hk⟩) := by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      apply (ih (Nat.lt_of_succ_lt hk)).trans
      apply Adj.reachable
      apply (ha _ _).mpr
      simp
  have hx := hr (p x).val (p x).isLt
  have hy := hr (p y).val (p y).isLt
  simpa using hx.symm.trans hy

end G57
