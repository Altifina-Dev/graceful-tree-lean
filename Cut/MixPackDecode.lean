import Cut.MixPackSheet

/-!
Project the selected rows back to the original component requests.
The numerical trace of an anchor is a single asset, so these
disjointness conclusions do not need a new graph encoding.
-/

namespace Cut.MixSelect.Sheet
open MixMark MixMenu MixRepair LibraryAccess Finset
open scoped Classical
noncomputable section

variable {S C R : Type*} [Fintype S] {u : S → ℤ} {M W : ℕ} {path : Bool}
    (p : Sheet R C M W u path) {zero : Bool} {marked : Finset Asset} {L : List R}

def Good (zero : Bool) (marked : Finset Asset) (L : List R) :=
  (∀ e ∈ L, e ∈ p.rows ∧ ∀ a ∈ (p.order e).need, accept path M zero marked a) ∧
  L.Pairwise (fun e f => (p.order e).component ≠ (p.order f).component ∧
    Disjoint (p.order e).need (p.order f).need)

variable [DecidableEq C] {w : 0 < W}

theorem unpack (chosen : Placement p.table w zero marked L) : p.Good zero marked L := by
  constructor
  · intro e he
    have m := (chosen.1 e he).1
    refine ⟨m,fun a ha => ?_⟩
    let x : Number path M := ⟨a,(p.valid e m).subset ha⟩
    exact (chosen.1 e he).2 _ ((p.request w e m x).mpr ha)
  refine chosen.2.imp_of_mem fun {e f} he hf clear => ?_
  have dis := disjoint_left.mp clear
  refine ⟨fun eq => dis ((p.component w e _).mpr rfl) ((p.component w f _).mpr eq),?_⟩
  refine disjoint_left.mpr fun a ha hb => ?_
  have m := (chosen.1 e he).1
  let x : Number path M := ⟨a,(p.valid e m).subset ha⟩
  exact dis ((p.request w e m x).mpr ha) ((p.request w f (chosen.1 f hf).1 x).mpr hb)

theorem load {D : MixWeight.Reserve path}
    (unit : ∀ i, p.mass (fun e => i = (p.order e).component) ≤ 1)
    (num : ∀ a ∈ numbers path M, p.mass (fun e => a ∈ (p.order e).need) ≤ supply D zero a)
    (w : 0 < W) (v : Object C path M) :
    p.table.total (fun e => hit (v ∈ p.table.covered (uses path C M u w) e)) ≤
      capacity C M D zero v := by
  cases v with
  | inl i => exact (p.token w i).trans_le (unit i)
  | inr a => exact (p.numerical w a).trans_le (num _ a.property)

theorem light {η : ℝ} (h : ∀ x y, y ≠ x →
    p.mass (fun e => x ∈ (p.order e).pack path ∧ y ∈ (p.order e).pack path) ≤ η) :
    p.table.Light η := fun x y ne => p.pair.trans_le (h x y ne)

#print axioms unpack
#print axioms load

end
end Cut.MixSelect.Sheet
