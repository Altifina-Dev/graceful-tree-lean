import Cut.JoinRoots

/-!
The common grid for the two openings. Within each tree, the order code
below puts parents first and groups children by the order of the parents.
Compressing the two classes separately gives the nonleaf and leaf ranks.
-/

namespace Cut.Join

open G57 Finset

namespace Grid

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height value : Principal m → ℕ}

def number (x : Principal m) := x.elim m Fin.val

theorem number_le (x : Principal m) : number x ≤ m := by
  cases x with
  | none => exact le_rfl
  | some i => exact i.isLt.le

theorem number_inj : Function.Injective (number (m := m)) := by
  intro x y he
  cases x <;> cases y <;> simp [number] at he ⊢ <;> omega

/-- The extra slot at a root also puts a singleton into the first class. -/
def branch (parent : Principal m → Principal m) (x : Principal m) : Bool :=
  decide (∃ y, parent y = x)

theorem parent_branch (parent : Principal m → Principal m) (x : Principal m) :
    branch parent (parent x) = true := decide_eq_true ⟨x,rfl⟩

structure Order (parent : Principal m → Principal m) (value : Principal m → ℕ) : Prop where
  zero : ∀ x, parent x = x → value x = 0
  next : ∀ x, parent x ≠ x → value x = (m+1)*(value (parent x) + 1) + number x

theorem order_exists (hr : PairRoots p cut side parent height) : ∃ value, Order parent value := by
  let rel := measure height
  let step := fun (x : Principal m) (f : ∀ y, rel.rel y x → ℕ) =>
    if h : parent x = x then 0 else (m+1)*(f (parent x) (hr.fall x h) + 1) + number x
  let v : Principal m → ℕ := rel.wf.fix step
  refine ⟨v,?_,?_⟩
  · intro x hx
    unfold v
    rw [WellFounded.fix_eq]
    exact dif_pos hx
  · intro x hx
    unfold v
    conv_lhs => rw [WellFounded.fix_eq]
    exact dif_neg hx

namespace Order

variable (h : Order parent value)
include h

theorem positive {x : Principal m} (hx : parent x ≠ x) : value (parent x) < value x := by
  rw [h.next x hx]
  have := Nat.le_mul_of_pos_left (value (parent x) + 1) (show 0 < m+1 by omega)
  omega

theorem children {x y : Principal m} (hx : parent x ≠ x) (hy : parent y ≠ y)
    (lt : value (parent x) < value (parent y)) : value x < value y := by
  have hc := Nat.mul_le_mul_left (m+1) (show value (parent x)+1+1 ≤ value (parent y)+1 by omega)
  rw [Nat.mul_succ (m+1) (value (parent x)+1)] at hc
  rw [h.next x hx,h.next y hy]
  have := number_le x
  omega

theorem monotone {x y : Principal m} (hx : parent x ≠ x) (hy : parent y ≠ y)
    (le : value x ≤ value y) : value (parent x) ≤ value (parent y) := by
  exact le_of_not_gt (fun lt => le.not_gt (h.children hy hx lt))

theorem unique (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) {x y : Principal m} (hs : side x = side y)
    (he : value x = value y) : x = y := by
  by_cases hx : parent x = x
  · by_cases hy : parent y = y
    · have hne := hd.separated
      rcases (hr.roots x).mp hx with rfl | rfl <;>
        rcases (hr.roots y).mp hy with rfl | rfl <;> first | rfl | exact (hne hs).elim |
          exact (hne hs.symm).elim
    · have := h.positive hy
      rw [h.zero _ hx] at he
      omega
  · by_cases hy : parent y = y
    · have := h.positive hx
      rw [h.zero _ hy] at he
      omega
    · have hp := le_antisymm (h.monotone hx hy he.le) (h.monotone hy hx he.ge)
      rw [h.next x hx,h.next y hy,hp] at he
      exact number_inj (Nat.add_left_cancel he)

end Order

def group (side : Principal m → Bool) (parent : Principal m → Principal m) (s b : Bool) :=
  univ.filter (fun x => side x = s ∧ branch parent x = b)

def index (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (x : Principal m) :=
  ((group side parent (side x) (branch parent x)).filter (fun y => value y < value x)).card

theorem index_lt (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (x : Principal m) :
    index side parent value x < (group side parent (side x) (branch parent x)).card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
  exact ⟨x,by simp [group],by simp⟩

theorem index_strict {x y : Principal m} (hs : side x = side y)
    (hb : branch parent x = branch parent y) (lt : value x < value y) :
    index side parent value x < index side parent value y := by
  unfold index
  rw [hs,hb]
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨x,by simp [group,hs,hb,lt],by simp⟩
  intro z hz
  obtain ⟨hz,hl⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,hl.trans lt⟩

theorem index_mono {x y : Principal m} (hs : side x = side y)
    (hb : branch parent x = branch parent y) (le : value x ≤ value y) :
    index side parent value x ≤ index side parent value y := by
  unfold index
  rw [hs,hb]
  apply card_le_card
  intro z hz
  obtain ⟨hz,hl⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,hl.trans_le le⟩

end Grid

#print axioms Grid.order_exists
#print axioms Grid.Order.unique

namespace Grid

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height value : Principal m → ℕ}

def place (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (x : Principal m) :=
  if branch parent x then 2 * index side parent value x
  else 2 * (index side parent value (parent x) + index side parent value x + 1) + 1

theorem bounded (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (x : Principal m) :
    place side parent value x ≤ 2*m+1 := by
  let parts := fun b => univ.filter (fun y => branch parent y = b)
  have size : (parts true).card + (parts false).card = m+1 := by
    have := filter_card_add_filter_neg_card_eq_card (s := univ) (fun y => branch parent y = true)
    simpa [parts] using this
  have bound (z : Principal m) :
      index side parent value z < (parts (branch parent z)).card := by
    apply lt_of_lt_of_le (index_lt _ _ _ _)
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.2⟩
  have h₁ := bound x
  have h₂ := bound (parent x)
  rw [parent_branch] at h₂
  unfold place
  cases h : branch parent x <;> rw [h] at h₁ <;> simp only [Bool.false_eq_true,
    if_true,if_false] <;> omega

theorem at_parent (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (x : Principal m) :
    place side parent value (parent x) = 2 * index side parent value (parent x) := by
  rw [place,parent_branch,if_pos rfl]

theorem parity (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (x : Principal m) :
    place side parent value x % 2 = if branch parent x then 0 else 1 := by
  unfold place
  split <;> omega

variable (hr : PairRoots p cut side parent height) (ho : Order parent value)
include hr ho

theorem parent_first {x : Principal m} (hx : parent x ≠ x) :
    place side parent value (parent x) < place side parent value x := by
  rw [at_parent,place]
  split
  · rename_i h
    have := index_strict (hr.same x) ((parent_branch parent x).trans h.symm) (ho.positive hx)
    omega
  · omega

theorem place_strict {x y : Principal m} (hs : side x = side y)
    (hb : branch parent x = branch parent y) (hlt : value x < value y) :
    place side parent value x < place side parent value y := by
  have hi := index_strict hs hb hlt
  rw [place,place,hb]
  split
  · omega
  · rename_i hn
    have hx : parent x ≠ x := fun he => hn (hb ▸ he ▸ parent_branch parent x)
    have hy : parent y ≠ y := fun he => hn (he ▸ parent_branch parent y)
    have h := ho.monotone hx hy hlt.le
    have hk := index_mono ((hr.same _).trans (hs.trans (hr.same _).symm))
      ((parent_branch _ _).trans (parent_branch _ _).symm) h
    omega

omit hr in
theorem root_zero {x : Principal m} (hx : parent x = x) :
    place side parent value x = 0 := by
  have hb : branch parent x = true := by simpa only [hx] using parent_branch parent x
  simp [place,hb,index,ho.zero x hx]

theorem sum_strict {x y : Principal m} (hs : side x = side y)
    (hx : parent x ≠ x) (hy : parent y ≠ y)
    (hb : branch parent x = branch parent y) (hlt : value x < value y) :
    place side parent value x + place side parent value (parent x) <
      place side parent value y + place side parent value (parent y) := by
  have h := ho.monotone hx hy hlt.le
  have hk := index_mono ((hr.same _).trans (hs.trans (hr.same _).symm))
    ((parent_branch _ _).trans (parent_branch _ _).symm) h
  have := place_strict hr ho hs hb hlt
  rw [at_parent,at_parent]
  omega

variable (hd : Division L p q side color cut)
include hd

theorem positions {x y : Principal m} (hs : side x = side y)
    (he : place side parent value x = place side parent value y) : x = y := by
  have hb : branch parent x = branch parent y := by
    have h := congrArg (· % 2) he
    dsimp only at h
    rw [parity,parity] at h
    cases hx : branch parent x <;> cases hy : branch parent y <;> simp [hx,hy] at h ⊢
  rcases lt_trichotomy (value x) (value y) with lt | eq | gt
  · exact ((place_strict hr ho hs hb lt).ne he).elim
  · exact ho.unique hr hd hs eq
  · exact ((place_strict hr ho hs.symm hb.symm gt).ne he.symm).elim

theorem sums {x y : Principal m} (hs : side x = side y)
    (hx : parent x ≠ x) (hy : parent y ≠ y)
    (he : place side parent value x + place side parent value (parent x) =
      place side parent value y + place side parent value (parent y)) : x = y := by
  have hb : branch parent x = branch parent y := by
    rw [at_parent,at_parent] at he
    have h₁ := parity side parent value x
    have h₂ := parity side parent value y
    cases h₃ : branch parent x <;> cases h₄ : branch parent y <;>
      simp only [h₃,h₄,Bool.false_eq_true,if_true,if_false] at h₁ h₂ <;> first | rfl | omega
  rcases lt_trichotomy (value x) (value y) with lt | eq | gt
  · exact ((sum_strict hr ho hs hx hy hb lt).ne he).elim
  · exact ho.unique hr hd hs eq
  · exact ((sum_strict hr ho hs.symm hy hx hb.symm gt).ne he.symm).elim

end Grid

#print axioms Grid.bounded
#print axioms Grid.positions
#print axioms Grid.sums

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}

/-- Every nonroot indexes the edge to its parent. Multiplying the grid
coordinates by a positive unit also separates the edge sums by that unit. -/
structure Coordinates (side : Principal m → Bool) (parent : Principal m → Principal m)
    (z : Principal m → ℕ) : Prop where
  bound : ∀ x, z x ≤ 2*m+1
  zero : ∀ x, parent x = x → z x = 0
  order : ∀ x, parent x ≠ x → z (parent x) < z x
  distinct : ∀ x y, side x = side y → z x = z y → x = y
  edges : ∀ x y, side x = side y → parent x ≠ x → parent y ≠ y →
    z x + z (parent x) = z y + z (parent y) → x = y

theorem Division.grid (hd : Division L p q side color cut) (hr : p.Rooted) :
    ∃ parent height z, PairRoots p cut side parent height ∧ Coordinates side parent z := by
  obtain ⟨parent,height,roots⟩ := hd.rooted hr
  obtain ⟨v,hv⟩ := Grid.order_exists roots
  exact ⟨parent,height,Grid.place side parent v,roots,Grid.bounded _ _ _,
    fun _ hx => Grid.root_zero hv hx,fun _ hx => Grid.parent_first roots hv hx,
    fun _ _ => Grid.positions roots hv hd,fun _ _ => Grid.sums roots hv hd⟩

#print axioms Division.grid

end Cut.Join
