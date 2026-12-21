import Cut.Class

/-!
The common representation for the two blocks and the final walk in a residue class.
Each entry records the leaf label, edge length, parent side and parent offset.
-/

namespace Cut.Hall
open Finset Walk

structure Entry where
  label : ℤ
  length : ℤ
  high : Bool
  d : ℤ
  deriving DecidableEq

/-- Fill the free labels `a + R` and lengths `R` with the indicated multiplicities. -/
structure Assignment (G : Finset Entry) (a Q : ℤ) (R : Set ℤ) (C : Counts) : Prop where
  labels : Set.BijOn Entry.label ↑G ((fun y => a + y) '' R)
  lengths : Set.BijOn Entry.length ↑G R
  actual : ∀ e ∈ G, ((e.label - Placement.parent a Q e.high e.d).natAbs : ℤ) = e.length
  counts : tally G Entry.high Entry.d = C

namespace Assignment

variable {α β γ : Type*}

private lemma push_bij {e : α → β} {f : β → γ} [DecidableEq β] {G : Finset α} {S : Set γ}
    (h : Set.BijOn (f ∘ e) ↑G S) : Set.BijOn f ↑(G.image e) S := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact h.mapsTo hx
  · intro b hb c hc eq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    exact congrArg e (h.injOn hx hy eq)
  · intro z hz
    obtain ⟨x, hx, e₁⟩ := h.surjOn hz
    exact ⟨e x, mem_image_of_mem e hx, e₁⟩

private lemma push_card {f : α → Entry} {G : Finset α}
    (hi : Set.InjOn f ↑G) (b : Bool) (x : ℤ) :
    ((G.image f).filter fun e => e.high = b ∧ e.d = x).card =
      (G.filter fun u => (f u).high = b ∧ (f u).d = x).card := by
  rw [filter_image]
  exact card_image_of_injOn (hi.mono (filter_subset _ _))

variable {a Q : ℤ} {R T : Set ℤ} {C E : Counts} {G H : Finset Entry}

theorem collect (s : Finset α) (high : α → Bool) (d : α → ℤ)
    (label length : α → ℤ) (hl : Set.BijOn label ↑s ((fun y => a + y) '' R))
    (hd : Set.BijOn length ↑s R)
    (actual : ∀ i ∈ s, ((label i - Placement.parent a Q (high i) (d i)).natAbs : ℤ) = length i) :
    ∃ G, Assignment G a Q R (tally s high d) := by
  let f (i : α) : Entry := ⟨label i, length i, high i, d i⟩
  have inj : Set.InjOn f ↑s := fun _ h _ h' e => hl.injOn h h' (congrArg Entry.label e)
  refine ⟨s.image f, push_bij (e := f) hl, push_bij (e := f) hd, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact actual i hi
  · ext i <;> simp only [tally, push_card inj] <;> rfl

private lemma merge_bij {f : Entry → ℤ}
    (hG : Set.BijOn f ↑G R) (hH : Set.BijOn f ↑H T) (dis : Disjoint R T) :
    Set.BijOn f ↑(G ∪ H) (R ∪ T) := by
  rw [coe_union]
  apply hG.union hH
  have ne {i j} (hi : i ∈ G) (hj : j ∈ H) : f i ≠ f j := by
    intro e
    exact Set.disjoint_left.mp dis (e ▸ hG.mapsTo hi) (hH.mapsTo hj)
  intro x hx y hy e
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hG.injOn hx hy e
  · exact (ne hx hy e).elim
  · exact (ne hy hx e.symm).elim
  · exact hH.injOn hx hy e

theorem union (g : Assignment G a Q R C) (h : Assignment H a Q T E) (dis : Disjoint R T) :
    Assignment (G ∪ H) a Q (R ∪ T) (C + E) := by
  have ds : Disjoint G H := disjoint_left.mpr fun _ hg hh =>
    Set.disjoint_left.mp dis (g.lengths.mapsTo hg) (h.lengths.mapsTo hh)
  refine ⟨?_, merge_bij g.lengths h.lengths dis, ?_, ?_⟩
  · rw [Set.image_union]
    apply merge_bij g.labels h.labels
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, eq⟩ ⟨z, hz, eq'⟩
    have e : x = z := add_left_cancel (eq.trans eq'.symm)
    exact Set.disjoint_left.mp dis (e ▸ hx) hz
  · intro e he
    exact (mem_union.mp he).elim (g.actual e) (h.actual e)
  · rw [← g.counts, ← h.counts]
    ext t <;> simp only [tally, filter_union, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
      rw [card_union_of_disjoint (disjoint_filter_filter ds), Nat.cast_add]

variable {i j : ℕ} {start : ℤ}

private theorem segments :
    stripSegment Q start i ∪ stripSegment Q (start + 4 * i) j =
      stripSegment Q start (i + j) := by
  ext x
  constructor
  · rintro (⟨k, hk, hk', he⟩ | ⟨k, hk, hk', he⟩)
    · exact ⟨k, hk, by omega, he⟩
    · exact ⟨k + i, by omega, by omega, by omega⟩
  · rintro ⟨k, hk, hk', he⟩
    by_cases h : k < i
    · exact Or.inl ⟨k, hk, h, he⟩
    · exact Or.inr ⟨k - i, by omega, by omega, by omega⟩

theorem append (g : Assignment G a Q (stripSegment Q start i) C)
    (h : Assignment H a Q (stripSegment Q (start + 4 * i) j) E)
    (upper : 2 * (start + 4 * ((i : ℤ) + j - 1)) < Q) :
    Assignment (G ∪ H) a Q (stripSegment Q start (i + j)) (C + E) := by
  rw [← segments]
  apply g.union h
  apply Set.disjoint_left.mpr
  rintro x ⟨k, hk, hk', he⟩ ⟨l, hl, hl', he'⟩
  omega

end Assignment

namespace Block

variable {ι : Type*} {p D r μ : ℕ} {d : ι → ℤ} {S : Finset ℤ}
variable {A : Block d p D S r μ} {a Q start : ℤ} {h : Bool}

theorem Fills.assignment (f : A.Fills a Q start h) :
    ∃ G, Assignment G a Q (stripSegment Q start (width p D r)) (A.used h) := by
  have he : (↑A.items : Set (Leaf ι)) = A.active := by ext l; exact A.mem_items l
  exact Assignment.collect A.items (parentHigh h) A.amount
    (A.label a Q (start + 4 * D)) (A.length Q (start + 4 * D) h)
    (by rw [he]; exact f.labels) (by rw [he]; exact f.lengths)
    (fun l hl => f.actual l ((A.mem_items l).mp hl))

end Block

/-- All labels and lengths of one residue class, with all prescribed parent counts. -/
theorem fill_class {C : Counts} {D μ r n : ℕ} (H : Class.Demand C D μ r n)
    (a Q start : ℤ) (lower : 0 < start) (upper : 2 * (start + 4 * ((n : ℤ) - 1)) < Q) :
    ∃ G, Assignment G a Q (stripSegment Q start n) C := by
  obtain ⟨A, B, F, hA, hB, he, hl, hd, hx⟩ := Class.full_class H a Q start lower upper
  obtain ⟨G, g⟩ := hA.assignment
  obtain ⟨K, k⟩ := hB.assignment
  let m := Class.usedWidth C D μ r
  let tail := start + 4 * (m : ℤ)
  obtain ⟨L, l⟩ := Assignment.collect F highParent displacement
    (label a Q tail) (length Q tail) hl hd hx
  have fit : m ≤ n := H.width_le
  have pair : Assignment (G ∪ K) a Q (stripSegment Q start m) (A.used true + B.used false) := by
    apply g.append k
    unfold m Class.usedWidth Class.first Class.second at fit
    omega
  have result := pair.append l (by change 2 * (start + 4 * ((m : ℤ) + (↑(n - m : ℕ) : ℤ) - 1)) < Q; omega)
  change Assignment _ a Q (stripSegment Q start (m + (n - m))) (A.used true + B.used false + stock F)
    at result
  rw [he, Nat.add_sub_of_le fit] at result
  exact ⟨_, result⟩

#print axioms fill_class

end Cut.Hall
