import Cut.MixWeightLegal
import Cut.MixWeightExposure

/-! Ordinary label and length requests expressed as events.
The count of raw surviving labels also includes pending anchors. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

theorem hit_eq (j x : ℤ) : hit j x = MixMenu.hit (x = j) := by
  by_cases e : x = j <;> simp [e,hit]

theorem retained_next {path : Bool} (i : Step path) (r : retained i.val.1) :
    ¬ retained i.val.2 := by
  intro t
  have a := i.2
  have b : i.val.1.val < arity path := i.val.1.isLt
  have c : i.val.2.val < arity path := i.val.2.isLt
  rcases t with t|⟨p,t⟩
  · omega
  have : arity path = 4 := if_pos p
  unfold retained at r
  omega

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def oldLabel (x : V) (j : ℤ) (z : Proposal V W path) :=
  P.U.Live (mode z) x ∧ P.U.value P.d.H z x = j

def oldEdge (g : Edge V) (j : ℤ) (z : Proposal V W path) :=
  P.U.Paid (mode z) g ∧ g.read (P.U.value P.d.H z) = j

theorem ordinary_vertex (x : V) (j : ℤ) (z : Proposal V W path) :
    P.U.ordinaryVertex (hit j) x z =
      MixMenu.hit (¬ P.U.Held (mode z) x ∧ P.U.value P.d.H z x = j) := by
  by_cases b : P.U.Inside x
  · obtain ⟨w,i,rfl⟩ := b
    rw [P.U.held_slot,P.U.value_slot]
    cases h : z.windows w <;>
      simp [ordinaryVertex,P.U.owner_slot,h,mode,Outcome.atPos,Outcome.full,hit_eq]
  have n : ¬ P.U.Held (mode z) x := by
    rintro ⟨w,i,e,_⟩
    exact b ⟨w,i,e⟩
  simp [ordinaryVertex,P.U.owner_out b,P.U.value_out _ _ b,n,hit_eq]

theorem external_paid {g : Edge V} (h : g ∈ P.s) (e : P.U.External g) (σ : W → Bool) :
    P.U.Paid σ g := by
  cases g with
  | contact x a => exact fun w i t _ => P.shape.respect _ h w i t
  | mobile x y =>
    constructor
    · intro w i k _
      have n : ¬ P.U.Inside y := Or.resolve_left e (fun m => m ⟨w,i,k⟩)
      exact P.U.linked_retained ((P.shape.respect _ h).1 w i k) n
    intro w i k _
    have n : ¬ P.U.Inside x := Or.resolve_right e (fun m => m ⟨w,i,k⟩)
    exact P.U.linked_retained ((P.shape.respect _ h).2 w i k) n

theorem link_paid (w : W) (i : Step path) (σ : W → Bool) :
    P.U.Paid σ (P.U.link P.s (w,i)) ↔ σ w ≠ true := by
  rcases P.U.link_cases P.s (w,i) with h|h <;>
    simp only [h,Paid,P.U.live_slot] <;> constructor
  · exact fun t a => retained_next i (t.1 a) (t.2 a)
  · exact fun n => ⟨fun a => (n a).elim,fun a => (n a).elim⟩
  · exact fun t a => retained_next i (t.2 a) (t.1 a)
  exact fun n => ⟨fun a => (n a).elim,fun a => (n a).elim⟩

theorem ordinary_edge {g : Edge V} (h : g ∈ P.s) (j : ℤ) (z : Proposal V W path) :
    P.U.ordinaryEdge P.d.H (hit j) g z = MixMenu.hit (P.oldEdge g j z) := by
  by_cases b : ∃ t, P.U.link P.s t = g
  · obtain ⟨⟨w,i⟩,rfl⟩ := b
    rw [P.U.ordinary_link,oldEdge,P.link_paid,P.U.link_read]
    cases e : z.windows w <;> simp [P.U.value_slot,mode,e,Outcome.atPos,Outcome.full,hit_eq]
  push Not at b
  have t := P.U.off_link P.s P.shape h b
  rw [P.U.ordinary_out P.d.H (hit j) t,oldEdge,and_iff_right (P.external_paid h t _),hit_eq]

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem edge_point {g : Edge V} (h : g ∈ P.s) (j : ℤ) :
    prob (P.U.proposals P.K) (P.oldEdge g j) ≤ 10/(P.d.H : ℝ) := by
  apply le_trans _ ((P.U.ordinary_atoms P.K P.nonneg P.regular P.shape).2 _ h j)
  exact le_of_eq (Pick.Law.avg_congr _ fun z _ => (P.ordinary_edge h j z).symm)

#print axioms edge_point
end Plan

end Cut.MixWeight
