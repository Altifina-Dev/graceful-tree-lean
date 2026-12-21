import Cut.MixWeightVisible

/-! Raw label bounds count a retained label whether or not its
window is pending. This includes the linear supply of parents. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem raw_label_le (x : V) (j : ℤ) :
    prob (P.U.proposals P.K) (P.oldLabel x j) ≤ P.L.labelAt P.d x j := by
  by_cases b : ∃ w i, P.U.slot w i = x ∧ retained i
  · obtain ⟨w,i,rfl,r⟩ := b
    have live (z : Proposal V W path) : P.U.Live (mode z) (P.U.slot w i) :=
      (P.U.live_slot _ _ _).mpr (fun _ => r)
    have eq (z : Proposal V W path) :
        MixMenu.hit (P.oldLabel (P.U.slot w i) j z) =
          hit j (P.U.value P.d.H z (P.U.slot w i)) := by
      rw [oldLabel,and_iff_right (live z),hit_eq]
    rw [prob,Pick.Law.avg_congr _ (fun z _ => eq z)]
    simp only [proposals,Pick.Law.avg_bind,P.U.retained_cond P.K _ w r (hit j),
      Layout.labelAt,atomAt,Layout.place]
    exact le_rfl
  have eq (z : Proposal V W path) : P.U.Live (mode z) x ↔ ¬ P.U.Held (mode z) x := by
    refine ⟨?_,fun h => P.U.not_held_live h⟩
    rintro h ⟨w,i,e,m⟩
    exact b ⟨w,i,e,h w i e m⟩
  apply le_trans _ (P.U.label_mono P.K x (hit j) (fun _ => by unfold hit; split <;> norm_num))
  apply le_of_eq
  exact Pick.Law.avg_congr _ fun z _ => by rw [P.ordinary_vertex,oldLabel,eq]

theorem label_point (x : V) (j : ℤ) :
    prob (P.U.proposals P.K) (P.oldLabel x j) ≤ 2/(P.d.H : ℝ) := by
  apply ((P.raw_label_le x j).trans (P.L.label_individual P.d x j)).trans
  have := P.d.h
  apply div_le_div_of_nonneg_right _ (by positivity)
  cases P.L.role x with
  | none => norm_num [Scheme.labelRate]
  | some q =>
    rw [Scheme.labelRate]
    linarith [(P.d.p.permitted P.d.val q).2]

theorem raw_range {z : Proposal V W path} (hz : z ∈ (P.U.proposals P.K).supp) {x : V}
    (l : P.U.Live (mode z) x) :
    P.U.value P.d.H z x ∈ P.d.range := by
  by_cases b : P.U.Held (mode z) x
  · obtain ⟨w,i,rfl,m⟩ := b
    obtain ⟨a,ma,e⟩ := P.raw_anchor hz m
    obtain ⟨u,hu,rfl⟩ := (P.D.mem_anchors).mp ma
    have r := (P.U.live_slot _ _ _).mp l m
    rw [P.U.value_slot,e,Outcome.atPos]
    rcases r with r|⟨p,r⟩
    · rw [Reserve.endAt,if_pos r]
      exact Reserve.anchor_range P.K.valid ma
    have g : MixRepair.Legal path (P.d.H-1) (u.assets path) := P.K.valid.legal u hu
    have v := g.allowed (.anchor u.a u.b) (by simp [MixRepair.Row.assets,p])
    simp only [MixRepair.Asset.Allowed,if_pos p] at v
    have d := P.K.valid.gap p u hu
    have h := P.d.h
    have k := P.d.r
    rw [Reserve.endAt,Draw.range,mem_Ico]
    split <;> omega
  rw [P.U.value_read P.d.H (σ := mode z) rfl]
  have u : P.U.bias P.d.H (mode z) x = 0 := by
    by_cases c : P.U.Inside x
    · obtain ⟨w,i,rfl⟩ := c
      simp only [P.U.held_slot] at b
      simp [bias,P.U.owner_slot,b]
    simp [bias,P.U.owner_out c]
  rw [u,add_zero]
  exact P.U.read_range P.K hz _

#print axioms label_point
#print axioms raw_range
end Plan

end Cut.MixWeight
