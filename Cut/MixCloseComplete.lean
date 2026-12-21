import Cut.MixCloseReached
import Cut.MixOpenLater

/-!
Selected rows to a graceful labeling. The component names in the
numerical layout may differ from the rooted component names.
We need only that each rooted component belongs to one numerical
component, so choosing the latter keeps whole rooted components.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixPlace (Choice Setting)
open MixMenu (Rates)
open scoped Classical
noncomputable section

variable {T : Tree} {J C W I : Type*} [Fintype W] {path : Bool} {mobile : Finset T.V}
    {P : MixWeight.Plan ↥mobile J C W path} {f : T.V → T.V}

theorem components (same : ∀ x y : ↥mobile, f x.val = f y.val → P.L.comp x = P.L.comp y)
    (Q : Finset C) : selected P Q = chosen mobile f ((selected P Q).image f) := by
  ext v
  rw [chosen,mem_filter]
  constructor
  · exact fun h => ⟨selected_sub _ _ h,mem_image_of_mem f h⟩
  rintro ⟨m,h⟩
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have eq := same y ⟨v,m⟩ e
  exact mem_image.mpr ⟨⟨v,m⟩,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp hy).2⟩,rfl⟩

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I]
    {M K X S G B u d Δ r b D n l : ℕ} {δ ε : ℝ} {k : ℤ}
    {s : Setting P I M K} {rows : List (Choice ↥mobile C W)}
    {F : Board T} {L V H : Finset T.V} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
    {p : MixMark.Library path M k r} {c : Rates (MixMark.width r)}
    {y : p.State c} {t : MixWeight.Tuple path → ℝ}

theorem complete (size : T.size = M+S+1) (h : F.Sound X S M)
    (sparse : Sparse T F.P F.p M G b) (menu : Menu T F.P F.p M S B A z)
    (a : Accuracy c d δ) (q : Limits M S G B b u d Δ n l 0 c.ψ δ ε)
    (fixedSize : (fixed T F.P F.p M).card ≤ n) (layer : L.card ≤ l)
    (outside : (((F.P ∪ mobile)ᶜ).card:ℝ) ≤ δ/2*M)
    (regular : Regular F H mobile f path D) (later : Later F path X S Δ d A mobile L V)
    (model : Model F mobile P M)
    (same : ∀ x y : ↥mobile, f x.val = f y.val → P.L.comp x = P.L.comp y)
    (equal : P.D = p.measure c t)
    (cert : p.Certified c A z S d Δ ε y)
    (good : s.sheet.Good s.zero (p.pool.store.marked c y) rows)
    (reach : P.Reached M u (δ/2) rows) : Graceful T.G := by
  let chosenRows := Picks.fromList P rows
  have safe := p.marked_safe c y
  have valid := Picks.valid good safe
  have placed := chosenRows.cover F
  rw [components same] at placed
  obtain ⟨U,plan,missing,guard⟩ :=
    later.plan regular (model.extends_board chosenRows) placed
  rw [← components same] at missing
  have rest : (U.card:ℝ) ≤ δ*M := by
    have le := Nat.cast_le (α := ℝ) |>.mpr missing
    rw [Nat.cast_add] at le
    unfold chosenRows at le
    linarith only [outside,le,reached_size good reach]
  have fit : Limits M S G B b u d Δ n l U.card c.ψ δ ε := {q with pieces := rest}
  have cov := reached_coverage good reach safe model h a.pos
  rw [equal] at cov
  exact certified size sparse menu fixedSize a fit cert (model.sound h valid)
    (model.pending _) plan (model.clean h valid) guard (valid.marks F) layer le_rfl cov

#print axioms complete

end
end Cut.MixClose
