import Cut.Walk
import Cut.Strips

/-!
Converting the walk of Section 12 into a strip assignment.
A finite set of arrows stores the assignment. Its two projections are
bijections onto the intervals consumed on the input and output lists.
-/

namespace Cut.Hall.Walk
open Finset

abbrev Slot := Bool × ℤ
abbrev Arrow := Slot × Slot
abbrev Index := Bool → ℤ

/-- Count a specified set of leaves by parent side and offset. -/
def tally {α : Type*} (S : Finset α) (high : α → Bool) (d : α → ℤ) : Counts :=
  (fun i => (S.filter fun e => high e = false ∧ d e = i).card,
   fun i => (S.filter fun e => high e = true ∧ d e = i).card)

def highParent (e : Arrow) : Bool := e.1.1 != e.2.1
def displacement (e : Arrow) : ℤ := Placement.direct e.1.1 e.1.2 e.2.2
def stock (G : Finset Arrow) := tally G highParent displacement

def chunk (i j : Index) : Set Slot := {v | i v.1 ≤ v.2 ∧ v.2 < j v.1}

def Flow (i j k l : Index) (C : Counts) : Prop :=
  (∀ s, i s ≤ j s) ∧ (∀ s, k s ≤ l s) ∧
  ∃ G : Finset Arrow, Set.BijOn (Prod.fst : Arrow → Slot) ↑G (chunk i j) ∧
    Set.BijOn (Prod.snd : Arrow → Slot) ↑G (chunk k l) ∧ stock G = C

variable {i j k l m n : Index} {C E : Counts} {x y u v : ℤ}

private lemma stock_union {G H : Finset Arrow} (h : Disjoint G H) :
    stock (G ∪ H) = stock G + stock H := by
  ext t <;> simp only [stock, tally, filter_union, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    rw [card_union_of_disjoint (disjoint_filter_filter h), Nat.cast_add]

private lemma union_bij {G H : Finset Arrow} {f : Arrow → Slot}
    (h₁ : Set.BijOn f ↑G (chunk i j)) (h₂ : Set.BijOn f ↑H (chunk j k))
    (hij : ∀ s, i s ≤ j s) (hjk : ∀ s, j s ≤ k s) :
    Set.BijOn f ↑(G ∪ H) (chunk i k) := by
  have eq : chunk i k = chunk i j ∪ chunk j k := by
    ext z
    have := hij z.1
    have := hjk z.1
    simp [chunk]
    omega
  have ne {a b} (ha : a ∈ G) (hb : b ∈ H) : f a ≠ f b := by
    intro he
    have h := (h₁.mapsTo ha).2
    rw [he] at h
    exact h.not_ge (h₂.mapsTo hb).1
  rw [coe_union, eq]
  apply h₁.union h₂
  intro a ha b hb he
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact h₁.injOn ha hb he
  · exact (ne ha hb he).elim
  · exact (ne hb ha he.symm).elim
  · exact h₂.injOn ha hb he

theorem Flow.join (f : Flow i j k l C) (g : Flow j m l n E) :
    Flow i m k n (C + E) := by
  obtain ⟨ij, kl, G, gi, go, rfl⟩ := f
  obtain ⟨jm, ln, H, hi, ho, rfl⟩ := g
  have hd : Disjoint G H := disjoint_left.mpr fun _ hg hh =>
    (gi.mapsTo hg).2.not_ge (hi.mapsTo hh).1
  exact ⟨fun s => (ij s).trans (jm s), fun s => (kl s).trans (ln s), G ∪ H,
    union_bij gi hi ij jm, union_bij go ho kl ln, stock_union hd⟩

private def inc (i : Index) (s : Bool) : Index := fun b => i b + if b = s then 1 else 0

private lemma inc_le (i : Index) (s b : Bool) : i b ≤ inc i s b := by
  unfold inc
  split <;> omega

private lemma chunk_inc (i : Index) (s : Bool) : chunk i (inc i s) = {(s, i s)} := by
  ext z
  obtain ⟨b, a⟩ := z
  by_cases hb : b = s <;> simp [chunk, inc, hb]
  omega

private lemma one_arrow (i k : Index) (s t : Bool) :
    Flow i (inc i s) k (inc k t) (stock {((s, i s), (t, k t))}) := by
  refine ⟨inc_le i s, inc_le k t, {((s, i s), (t, k t))}, ?_, ?_, rfl⟩
  · rw [chunk_inc, coe_singleton]
    exact Set.bijOn_singleton.mpr rfl
  · rw [chunk_inc, coe_singleton]
    exact Set.bijOn_singleton.mpr rfl

/-- The four expressions for the two coordinates also encode equality of the
numbers of inputs and outputs used. -/
def At (i k : Index) (x y : ℤ) : Prop :=
  i false - k false = x ∧ k true - i true = x ∧
  i false - k true = y ∧ k false - i true = y

private lemma single_charge (s t : Bool) (x y : ℤ) :
    stock {((s, x), (t, y))} =
      if s = t then col (Placement.direct s x y) 1 else row (Placement.direct s x y) 1 := by
  cases s <;> cases t <;> ext z <;>
    simp [stock, tally, highParent, displacement, col, row, filter_singleton] <;>
    split_ifs <;> simp_all

/-- The monotone counters convert each path, including any composite of paths,
to a matching from the consumed inputs onto the consumed outputs. -/
theorem Path.realize (P : Path x y u v C) (h : At i k x y) :
    ∃ j l, At j l u v ∧ Flow i j k l C := by
  induction P generalizing i k with
  | stay =>
    refine ⟨i, k, h, fun _ => le_rfl, fun _ => le_rfl, ∅, ?_, ?_, ?_⟩
    · simp [chunk]
      ext z
      simp
    · simp [chunk]
      ext z
      simp
    · ext t <;> simp [stock, tally]
  | up x y =>
    refine ⟨inc i false, inc k false, ?_, ?_⟩
    · simp [At, inc] at h ⊢
      omega
    · have arrow := one_arrow i k false false
      simpa [single_charge, Placement.direct, h.1] using arrow
  | down x y =>
    refine ⟨inc i true, inc k true, ?_, ?_⟩
    · simp [At, inc] at h ⊢
      omega
    · have arrow := one_arrow i k true true
      simpa [single_charge, Placement.direct, h.2.1] using arrow
  | right x y =>
    refine ⟨inc i false, inc k true, ?_, ?_⟩
    · simp [At, inc] at h ⊢
      omega
    · have arrow := one_arrow i k false true
      simpa [single_charge, Placement.direct, h.2.2.1] using arrow
  | left x y =>
    refine ⟨inc i true, inc k false, ?_, ?_⟩
    · simp [At, inc] at h ⊢
      omega
    · have arrow := one_arrow i k true false
      simpa [single_charge, Placement.direct, h.2.2.2] using arrow
  | join _ _ first second =>
    obtain ⟨a, b, hab, f⟩ := first h
    obtain ⟨c, d, hcd, g⟩ := second hab
    exact ⟨c, d, hcd, f.join g⟩

variable {α : Type*} {S : Finset α} {I : Finset ℤ} {side : α → Bool} {d : α → ℤ}

def total (I : Finset ℤ) (C : Counts) : ℤ := ∑ x ∈ I, (C.1 x + C.2 x)

theorem tally_side (S : Finset α) (side : α → Bool) (d : α → ℤ) (i : ℤ) :
    (tally S side d).1 i + (tally S side d).2 i = ((S.filter fun e => d e = i).card : ℤ) := by
  have f := (S.filter fun e => d e = i).filter_card_add_filter_neg_card_eq_card
    (fun e => side e = false)
  simp only [filter_filter, Bool.not_eq_false, and_comm] at f
  unfold tally
  dsimp
  rw [← Nat.cast_add]
  exact congrArg Nat.cast f

theorem tally_total (support : ∀ e ∈ S, d e ∈ I) :
    total I (tally S side d) = S.card := by
  simp only [total, tally_side, ← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise support).symm

theorem tally_sums (side : α → Bool) (support : ∀ e ∈ S, d e ∈ I) :
    (∑ i ∈ I, (tally S side d).1 i) = ((S.filter fun e => side e = false).card : ℤ) ∧
    (∑ i ∈ I, (tally S side d).2 i) = ((S.filter fun e => side e = true).card : ℤ) ∧
    (∑ i ∈ I, i * ((tally S side d).1 i + (tally S side d).2 i)) = ∑ e ∈ S, d e := by
  have sum (b : Bool) : (∑ i ∈ I, ((S.filter fun e => side e = b ∧ d e = i).card : ℤ)) =
      ((S.filter fun e => side e = b).card : ℤ) := by
    have h : ∀ e ∈ S.filter (fun e => side e = b), d e ∈ I :=
      fun e he => support e (mem_filter.mp he).1
    have eq := card_eq_sum_card_fiberwise h
    simp only [filter_filter] at eq
    rw [← Nat.cast_sum, eq]
  refine ⟨sum false, sum true, ?_⟩
  simp only [tally_side]
  have eq := sum_fiberwise_of_maps_to' support (fun i => i)
  simpa only [sum_const, nsmul_eq_mul, mul_comm] using eq

theorem support_tally (h : ∀ i ∉ I, (tally S side d).1 i = 0 ∧ (tally S side d).2 i = 0) :
    ∀ e ∈ S, d e ∈ I := by
  intro e he
  by_contra hn
  have hz := tally_side S side d (d e)
  rw [(h _ hn).1, (h _ hn).2] at hz
  have hp : 0 < (S.filter fun z => d z = d e).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  omega

def interval (w : ℕ) : Set Slot := chunk (fun _ => 0) (fun _ => w)

/-- Every closed walk uses each slot of the prescribed interval once on each list. -/
theorem Path.closed {w : ℕ} (P : Path 0 0 0 0 C)
    (outside : ∀ i ∉ I, C.1 i = 0 ∧ C.2 i = 0) (quota : total I C = 2 * w) :
    ∃ G : Finset Arrow, Set.BijOn (Prod.fst : Arrow → Slot) ↑G (interval w) ∧
      Set.BijOn (Prod.snd : Arrow → Slot) ↑G (interval w) ∧ stock G = C := by
  obtain ⟨j, l, atEnd, fj, _, G, hin, hout, hC⟩ :=
    P.realize (i := fun _ => 0) (k := fun _ => 0) (by simp [At])
  subst C
  have all := support_tally (S := G) (side := highParent) (d := displacement) outside
  have card : (G.card : ℤ) = 2 * w := (tally_total (side := highParent) all).symm.trans quota
  have eq : chunk (fun _ => 0) j =
      ↑((univ : Finset Bool) ×ˢ Ico (0 : ℤ) (j false)) := by
    ext z
    have hz : j z.1 = j false := by cases z.1 <;> unfold At at atEnd <;> omega
    simp [chunk, hz]
  rw [eq] at hin
  have sz := hin.finsetCard_eq
  rw [card_product, card_univ, Fintype.card_bool, Int.card_Ico] at sz
  have ht : 0 ≤ j false := fj false
  unfold At at atEnd
  have hj : j = fun _ => (w : ℤ) := by funext s; cases s <;> omega
  have hl : l = fun _ => (w : ℤ) := by funext s; cases s <;> omega
  rw [← eq, hj] at hin
  rw [hl] at hout
  exact ⟨G, hin, hout, rfl⟩

variable {w : ℕ} {a Q start : ℤ}

private theorem interval_coord (upper : 2 * (start + 4 * ((w : ℤ) - 1)) < Q) :
    Set.BijOn (Placement.coord Q start) (interval w) (stripSegment Q start w) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, k⟩ ⟨hk, hk'⟩
    exact ⟨k, hk, hk', by cases s <;> simp [Placement.coord]⟩
  · rintro ⟨s, i⟩ hi ⟨t, j⟩ hj e
    change 0 ≤ i ∧ i < w at hi
    change 0 ≤ j ∧ j < w at hj
    cases s <;> cases t <;> simp [Placement.coord] at e ⊢ <;> omega
  · rintro z ⟨k, hk, hk', e | e⟩
    · exact ⟨(false, k), ⟨hk, hk'⟩, e.symm⟩
    · exact ⟨(true, k), ⟨hk, hk'⟩, e.symm⟩

def label (a Q start : ℤ) (e : Arrow) := a + Placement.coord Q start e.1
def length (Q start : ℤ) (e : Arrow) := Placement.coord Q start e.2

private theorem arrow_difference (a : ℤ) (lower : 0 < start)
    (upper : 2 * (start + 4 * ((w : ℤ) - 1)) < Q)
    (e : Arrow) (h : e.2 ∈ interval w) :
    ((label a Q start e - Placement.parent a Q (highParent e) (displacement e)).natAbs : ℤ) =
      length Q start e := by
  obtain ⟨⟨s, i⟩, ⟨t, j⟩⟩ := e
  change 0 ≤ j ∧ j < w at h
  have valid : 0 < Placement.coord Q start (t, j) := by
    cases t <;> simp [Placement.coord] <;> omega
  cases s <;> cases t
  · exact Placement.direct_rule a Q start true false i j valid
  · exact Placement.direct_rule a Q start false false i j valid
  · exact Placement.direct_rule a Q start false true i j valid
  · exact Placement.direct_rule a Q start true true i j valid

/-- Convert any closed walk of the right size to integer labels and lengths. -/
theorem Path.fill (P : Path 0 0 0 0 C)
    (outside : ∀ i ∉ I, C.1 i = 0 ∧ C.2 i = 0) (quota : total I C = 2 * w)
    (a : ℤ) (lower : 0 < start) (upper : 2 * (start + 4 * ((w : ℤ) - 1)) < Q) :
    ∃ G : Finset Arrow, stock G = C ∧
      Set.BijOn (label a Q start) ↑G ((fun x => a + x) '' stripSegment Q start w) ∧
      Set.BijOn (length Q start) ↑G (stripSegment Q start w) ∧
      ∀ e ∈ G,
        ((label a Q start e - Placement.parent a Q (highParent e) (displacement e)).natAbs : ℤ)
          = length Q start e := by
  obtain ⟨G, hin, hout, hC⟩ := P.closed outside quota
  have coords := interval_coord upper
  have inj : Set.InjOn (fun x => a + x) (stripSegment Q start w) :=
    fun _ _ _ _ h => add_left_cancel h
  exact ⟨G, hC, inj.bijOn_image.comp (coords.comp hin), coords.comp hout,
    fun e he => arrow_difference a lower upper e (hout.mapsTo he)⟩

theorem donor_assignment {μ : ℕ}
    (outside : ∀ i ∉ Icc (-(μ : ℤ)) μ, C.1 i = 0 ∧ C.2 i = 0)
    (supply : ∀ i ∈ Icc (-(μ : ℤ)) μ, 10 ≤ C.1 i ∧ 10 ≤ C.2 i)
    (par : Parity (Icc (-(μ : ℤ)) μ) C) (quota : total (Icc (-(μ : ℤ)) μ) C = 2 * w)
    (a : ℤ) (lower : 0 < start) (upper : 2 * (start + 4 * ((w : ℤ) - 1)) < Q) :
    ∃ G : Finset Arrow, stock G = C ∧
      Set.BijOn (label a Q start) ↑G ((fun x => a + x) '' stripSegment Q start w) ∧
      Set.BijOn (length Q start) ↑G (stripSegment Q start w) ∧
      ∀ e ∈ G,
        ((label a Q start e - Placement.parent a Q (highParent e) (displacement e)).natAbs : ℤ)
          = length Q start e := by
  have path := donor_square (z := 0) (by omega) (by omega)
    (fun i hi => outside i (by rw [mem_Icc]; omega))
    (fun i hi hi' => supply i (mem_Icc.mpr ⟨hi, hi'⟩)) par
  exact path.fill outside quota a lower upper

#print axioms donor_assignment

end Cut.Hall.Walk
