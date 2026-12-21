import Cut.MixWeightIndex

/-! Every numerical coordinate of a proposal is in the extended
interval, including the first coordinate of each pending anchor. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def Draw.range (d : Draw) := Ico (-d.R) (d.H+d.R)

theorem Draw.entry_range (d : Draw) {e y : ℤ} (he : e ∈ offsets d.R)
    (hy : y ∈ (d.entry e).supp) : y ∈ d.range := by
  obtain ⟨t,ht,m⟩ := (Pick.Law.mem_bind _ _).mp hy
  obtain ⟨x,hx,rfl⟩ := (Pick.Law.mem_map _).mp m
  have ht' : t ∈ offsets d.R := ht
  have hx' : x ∈ ranks d.H := hx
  rw [range,mem_Ico]
  rw [mem_offsets] at he ht'
  rw [mem_ranks] at hx'
  omega

variable {V J C W : Type*} {L : Layout V J C} {path : Bool} {d : Draw} {D : Reserve path}

theorem Reserve.anchor_range {b : ℝ} (v : D.Valid d.H b) {a : ℤ} (ha : a ∈ D.anchors) :
    a ∈ d.range := by
  obtain ⟨u,hu,rfl⟩ := D.mem_anchors.mp ha
  have h : MixRepair.Legal path (d.H-1) (u.assets path) := v.legal u hu
  have r := d.r
  have p := d.h
  rw [Draw.range,mem_Ico]
  cases path
  · have g := h.allowed (.anchor u.a u.a) (by simp [MixRepair.Row.assets])
    simp only [MixRepair.Asset.Allowed,Bool.false_eq_true,if_false] at g
    omega
  have g := h.allowed (.anchor u.a u.b) (by simp [MixRepair.Row.assets])
  simp only [MixRepair.Asset.Allowed,if_true] at g
  omega

namespace Windows
variable (U : Windows L path W)
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem read_range {z : Proposal V W path} (hz : z ∈ (U.proposals K).supp)
    (i : Index V W path) : z.read i ∈ d.range := by
  obtain ⟨e,he,h⟩ := (Pick.Law.mem_bind _ _).mp hz
  obtain ⟨x,hx,y⟩ := (Pick.Law.mem_bind _ _).mp h
  obtain ⟨t,ht,rfl⟩ := (Pick.Law.mem_map _).mp y
  have b : ∀ c, e c ∈ offsets d.R := (Pick.mem_menus _).mp he
  have zero : 0 ∈ d.range := by
    have := d.r
    have := d.h
    rw [Draw.range,mem_Ico]
    omega
  cases i with
  | inl v => exact mem_Ico.mpr (L.shifted_range d b hx v)
  | inr i =>
    obtain ⟨w,j⟩ := i
    have k : t w ∈ Correction.support d D (U.center e w) := (Pick.mem_menus _).mp ht w
    change Request.read (t w) j ∈ d.range
    rcases mem_disjSum.mp k with ⟨u,hu,eq⟩|⟨a,ha,eq⟩
    · rw [← eq]
      cases j with
      | none => exact zero
      | some j =>
        exact d.entry_range (b (L.comp (U.slot w (Reserve.first path))))
          ((Pick.mem_menus _).mp hu j)
    rw [← eq]
    cases j with
    | none => exact Reserve.anchor_range K.valid ha
    | some _ => exact zero

#print axioms read_range
end Windows

end Cut.MixWeight
