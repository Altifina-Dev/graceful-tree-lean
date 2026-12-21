import Cut.RestoreMatch

/-!
Arbitrary named leaves together with the restored edges occupy the two
original intervals exactly. The indices on the left summand are the new
vertices of the signed construction, with each edge indexed by its child.
-/

namespace Cut.Restore.Signed
open Finset
open Cut.Hall (Placement)
open Cut.Hall.Walk (tally total)

variable {U : Type*}
variable {I n D μ q : ℕ} {a Q S b E : ℤ}

def source (L : List Edge) (a Q : ℤ) (hi : U → Bool) (d : U → ℤ) :
    {e // e ∈ L} ⊕ U → ℤ :=
  Sum.elim (fun e => e.val.src.label a Q) (fun u => Placement.parent a Q (hi u) (d u))

def Complete (L : List Edge) (a Q : ℤ) (I : ℕ) (hi : U → Bool) (d : U → ℤ) :=
  ∃ (label : {e // e ∈ L} ⊕ U ≃ Set.Icc (a + I) (a + Q - I))
    (length : {e // e ∈ L} ⊕ U ≃ Set.Icc (I : ℤ) (Q - I)),
    (∀ e : {e // e ∈ L}, (label (.inl e)).val = e.val.atLabel a Q) ∧
    ∀ z, mag ((label z).val - source L a Q hi d z) = (length z).val

private theorem used_subset {T : Finset ℤ} (sub : T ⊆ Icc (I : ℤ) (ceiling n I))
    (upper : 2 * ceiling n I < Q) (u : ℤ → Bool) :
    point Q u '' (T : Set ℤ) ⊆ Set.Icc (I : ℤ) (Q - I) := by
  rintro x ⟨i, hi, rfl⟩
  have := mem_Icc.mp (sub hi)
  unfold point
  split <;> exact ⟨by omega, by omega⟩

private theorem translate (a : ℤ) (I : ℕ) (Q : ℤ) :
    (fun x => a + x) '' Set.Icc (I : ℤ) (Q - I) = Set.Icc (a + I) (a + Q - I) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hl,hh⟩, rfl⟩
    exact ⟨by dsimp; omega, by dsimp; omega⟩
  · rintro ⟨hl,hh⟩
    exact ⟨x - a, ⟨by omega, by omega⟩, by dsimp; omega⟩

theorem Taken.complete {L : List Edge} {u v : ℤ → Bool}
    (h : Taken L a Q u v) (sub : depths L ⊆ Icc (I : ℤ) (ceiling n I))
    (upper : 2 * ceiling n I < Q) (hi : U → Bool) (d : U → ℤ)
    (label : U ≃ ((fun x => a + x) '' free I Q (depths L) u))
    (length : U ≃ free I Q (depths L) v)
    (real : ∀ z, mag ((label z).val - Placement.parent a Q (hi z) (d z)) = (length z).val) :
    Complete L a Q I hi d := by
  let R := point Q u '' (depths L : Set ℤ)
  have add : Set.InjOn (fun x => a + x) R := fun _ _ _ _ e => add_left_cancel e
  have dis : Disjoint ((fun x => a + x) '' R) ((fun x => a + x) '' free I Q (depths L) u) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, e⟩ ⟨z, hz, e'⟩
    have eq : x = z := add_left_cancel (e.trans e'.symm)
    exact hz.2 (eq ▸ hx)
  have eqL : (fun x => a + x) '' R ∪ (fun x => a + x) '' free I Q (depths L) u =
      Set.Icc (a + I) (a + Q - I) := by
    unfold R free
    rw [← Set.image_union, Set.union_diff_cancel (used_subset sub upper u), translate]
  obtain ⟨lab, hl⟩ := splice ((add.bijOn_image.comp h.labels).equiv _) label dis eqL
  obtain ⟨len, hr⟩ := splice (h.lengths.equiv _) length Set.disjoint_sdiff_right
    (Set.union_diff_cancel (used_subset sub upper v))
  have assigns (e : {e // e ∈ L}) : (lab (.inl e)).val = e.val.atLabel a Q := by
    rw [hl]
    change a + (e.val.atLabel a Q - a) = _
    omega
  refine ⟨lab, len, assigns, ?_⟩
  rintro (e | z)
  · erw [assigns e, hr (.inl e)]
    rfl
  · erw [hl (.inr z), hr (.inr z)]
    exact real z

variable [Fintype U]

/-- The forbidden set is chosen before any signed coordinates. The same
set works for every successful restoration with the indicated size. -/
theorem restore_and_fill (P : Finset UnitSlot) (a : ℤ) (hi : U → Bool) (d : U → ℤ)
    (hQ : (4 : ℤ) ∣ Q) (pos : 0 < I)
    (upper : 2 * (ceiling n I + S) < Q) (hμ : 64 ≤ μ) (small : μ ≤ D)
    (hm : 4 * (D : ℤ) < ceiling n I + S + 1)
    (wide : 4 * (μ : ℤ) ≤ S) (cap : 2 * S ≤ q * (4 * (μ : ℤ)))
    (start : 0 < b) (spread : 0 ≤ E) (span : 8 * (b + E) < S) (res : b % 3 = 1)
    (bounds : ∀ z ∈ P, b ≤ (ofLex z).1 ∧ (ofLex z).1 ≤ b + E ∧ (ofLex z).1 % 3 = 1)
    (room : (bases I (ceiling n I)).card ≤ P.card)
    (few : 16 * E < (μ : ℤ) / 3) (budget : 32 * E ≤ I)
    (resources : Resources (tally univ hi d) D μ q P)
    (quota : total (Hall.band D) (tally univ hi d) + n = Q - 2 * (I : ℤ) + 1) :
    ∃ F : Finset ℤ, F.card ≤ I ∧
      ∀ L R, Good L R F n I → L.length = n → Complete L a Q I hi d := by
  obtain ⟨F, hf, use⟩ := finish_after_restoration P a hQ (show (0 : ℤ) < I by omega)
    (by unfold ceiling; omega) upper hμ small hm wide cap start spread span res bounds room few budget
  refine ⟨F, by omega, ?_⟩
  intro L R g size
  have range : 2 * ceiling n I < Q := by omega
  obtain ⟨card, sub, dis, u, v, t⟩ := g.positions a range
  obtain ⟨lab, len, σ, G, fill, grid⟩ := use _ sub dis u v _ resources (by rwa [card, size])
  obtain ⟨label, length, real⟩ := fill.named hi d lab len grid
  exact t.complete sub range hi d label length real

#print axioms restore_and_fill

end Cut.Restore.Signed
