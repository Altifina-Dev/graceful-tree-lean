import Cut.MixSelectCharge

/-!
Grouping a contact. An ordinary label and a length give a single
object at a listed site. Either number recovers the other once the
site is known. The two numbers lie in one common block.
-/

namespace Cut.MixSelect
open MixMenu Finset
open scoped Classical
noncomputable section

structure Grid (V G S : Type*) (M W : ℕ) where
  pos : 0 < W
  site : G → S
  offset : S → ℤ
  label : G → V
  fee : G → V
  value : V → ℤ
  split : ∀ g h, label g ≠ fee h
  left : ∀ g, 1 ≤ value (label g) ∧ value (label g) ≤ M
  step : ∀ g, value (label g) - value (fee g) = offset (site g)
  simple : ∀ g h, site g = site h → value (label g) = value (label h) → g = h
  same : ∀ g, value (label g) / W = value (fee g) / W

namespace Grid
variable {V G S : Type*} {M W : ℕ} (p : Grid V G S M W)

def index (g : G) := p.value (p.label g) / W

def coordinate (g : G) := (p.site g,p.value (p.label g))

theorem injective : Function.Injective p.coordinate := by
  intro g h e
  exact p.simple g h (congrArg Prod.fst e) (congrArg Prod.snd e)

variable [DecidableEq V]

def group (g : G) := ({p.label g,p.fee g} : Finset V)

theorem index_eq {g : G} {v : V} (h : v ∈ p.group g) : p.index g = p.value v / W := by
  rcases mem_insert.mp h with rfl|e
  · rfl
  rw [mem_singleton.mp e]
  exact p.same g

theorem single {g h : G} {v : V} (a : v ∈ p.group g) (b : v ∈ p.group h)
    (e : p.site g = p.site h) : g = h := by
  apply p.simple _ _ e
  have cmp : p.value (p.label g) - p.value (p.fee g) =
      p.value (p.label h) - p.value (p.fee h) := by rw [p.step,p.step,e]
  simp only [group,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with b|b
  · rw [b]
  · exact (p.split g h b).elim
  · exact (p.split h g b.symm).elim
  rw [b] at cmp
  omega

variable [Fintype G] [Fintype S]

theorem bounded : Bounded (2+Fintype.card S) p.group := by
  constructor
  · intro g
    exact (card_insert_le _ _).trans (by simp)
  intro v
  let s := univ.filter (fun g => v ∈ p.group g)
  have simple : Set.InjOn p.site s := fun _ a _ b e =>
    p.single (mem_filter.mp a).2 (mem_filter.mp b).2 e
  refine ⟨s,?_,fun g h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [← card_image_of_injOn simple]
  exact (card_le_univ _).trans (Nat.le_add_left _ _)

include p in
omit [DecidableEq V] in
theorem count : Fintype.card G ≤ Fintype.card S * M := by
  let t := (univ : Finset S) ×ˢ Icc (1:ℤ) M
  have sub : univ.image p.coordinate ⊆ t :=
    image_subset_iff.mpr fun g _ => mem_product.mpr ⟨mem_univ _,mem_Icc.mpr (p.left g)⟩
  have le := card_le_card sub
  unfold t at le
  rw [card_image_of_injective _ p.injective,card_univ,card_product,card_univ,Int.card_Icc,
    show ((M:ℤ)+1-1).toNat = M by omega] at le
  exact le

abbrev Block := ↥(univ.image p.index)

def block (g : G) : p.Block := ⟨p.index g,mem_image_of_mem _ (mem_univ _)⟩

omit [DecidableEq V] [Fintype S] in
theorem blocks : Fintype.card p.Block ≤ Fintype.card G := by
  rw [Fintype.card_coe]
  exact card_image_le.trans_eq (card_univ)

omit [DecidableEq V] in
theorem local_size (i : p.Block) :
    (univ.filter (fun g => p.block g = i)).card ≤ Fintype.card S * W := by
  let s := univ.filter (fun g => p.block g = i)
  let t := (univ : Finset S) ×ˢ Ico ((W:ℤ)*i.val) ((W:ℤ)*i.val+W)
  have sub : s.image p.coordinate ⊆ t := by
    refine image_subset_iff.mpr fun g m => mem_product.mpr ⟨mem_univ _,mem_Ico.mpr ?_⟩
    have e : p.value (p.label g) / W = i.val := congrArg Subtype.val (mem_filter.mp m).2
    have pos : 0 < (W:ℤ) := by exact_mod_cast p.pos
    have eq := Int.emod_add_mul_ediv (p.value (p.label g)) W
    rw [e] at eq
    have low := Int.emod_nonneg (p.value (p.label g)) pos.ne'
    have high := Int.emod_lt_of_pos (p.value (p.label g)) pos
    change (W:ℤ)*i.val ≤ p.value (p.label g) ∧ _
    unfold coordinate
    dsimp
    omega
  have le := card_le_card sub
  unfold t at le
  rw [card_image_of_injective _ p.injective,card_product,card_univ,Int.card_Ico,
    show ((W:ℤ)*i.val+W-W*i.val).toNat = W by omega] at le
  exact le

#print axioms bounded
#print axioms local_size

end Grid
end
end Cut.MixSelect
