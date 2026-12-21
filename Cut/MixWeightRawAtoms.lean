import Cut.MixWeightResults

/-! No single ordinary request increases under the window
correction. The aggregate cancellation is not needed here. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable {d : Draw} {D : Reserve path}
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem label_mono (x : V) (f : ℤ → ℝ) (nn : ∀ i, 0 ≤ f i) :
    (U.proposals K).avg (U.ordinaryVertex f x) ≤ (L.place d).avg (fun z => f (z x)) := by
  by_cases b : U.Inside x
  · obtain ⟨w,i,rfl⟩ := b
    have eq : U.ordinaryVertex f (U.slot w i) =
        fun z => Outcome.full (fun t => f (t i)) (z.windows w) := by
      funext z
      simp only [ordinaryVertex,U.owner_slot]
    rw [eq,U.ordinary_label K w i f]
    exact sub_le_self _ (mul_nonneg (by positivity)
      (Reserve.rows_nonneg K.valid (fun _ => nn _)))
  have eq : U.ordinaryVertex f x = fun z => f (z.outer x) := by
    funext z
    simp only [ordinaryVertex,U.owner_out b]
  rw [eq,U.proposals_outer K (fun z => f (z x))]

variable {ω : ℝ} {s : Finset (Edge V)} {o : ℕ}

theorem edge_mono (h : U.Fits s) {g : Edge V} (hg : g ∈ s)
    (a : L.Admissible g) (f : ℤ → ℝ) (nn : ∀ i, 0 ≤ f i) :
    (U.proposals K).avg (U.ordinaryEdge d.H f g) ≤
      (L.place d).avg (fun z => f (g.read z)) := by
  by_cases b : ∃ t, U.link s t = g
  · obtain ⟨⟨w,i⟩,rfl⟩ := b
    change (U.proposals K).avg (fun z => U.ordinaryEdge _ _ _ z) ≤ _
    simp only [U.ordinary_link s,U.link_read s]
    rw [U.ordinary_step K w _ _ i.property (fun y => f |y|)]
    exact sub_le_self _ (mul_nonneg (by positivity)
      (Reserve.rows_nonneg K.valid (fun _ => nn _)))
  push Not at b
  have out := U.off_link s h hg b
  exact le_of_eq (((U.proposals K).avg_congr (fun z _ => U.ordinary_out d.H f out z)).trans
    (U.external K a (h.respect _ hg) out f))

theorem ordinary_atoms (w : 0 ≤ ω) (m : L.Regular d ω s o) (h : U.Fits s) :
    (∀ x j, (U.proposals K).avg (U.ordinaryVertex (hit j) x) ≤
      (1+8*d.p.labelRate (L.role x))/d.H) ∧
    ∀ g ∈ s, ∀ j, (U.proposals K).avg (U.ordinaryEdge d.H (hit j) g) ≤ 10/(d.H : ℝ) := by
  have n (j i : ℤ) : 0 ≤ hit j i := by unfold hit; split <;> norm_num
  exact ⟨fun x j => (U.label_mono K x _ (n j)).trans (L.label_individual d x j),
    fun g hg j => (U.edge_mono K h hg (m.valid _ hg) _ (n j)).trans
      ((L.point d w m).1 g hg j)⟩

#print axioms ordinary_atoms
end Windows

end Cut.MixWeight
