import Cut.MixWeightProcessed

/-! Pending anchor labels are never changed. The frozen path ends
already avoid the fixed labels before the traversal. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows MixRepair

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

theorem pending_unchanged {q : State V W path} (p : ∀ x ∈ q.changed, ¬ P.frozen q.raw x)
    {w : W} (h : P.pending q w = true) {i : Pos path} (r : retained i) :
    P.U.slot w i ∉ q.changed := by
  intro t
  by_cases b : path = true
  · exact p _ t ⟨b,w,i,rfl,P.pending_raw h⟩
  have e : i = Reserve.first path := Fin.ext (r.resolve_right (fun g => b g.1))
  have g : P.first w ∉ q.changed := by
    have := (Bool.and_eq_true _ _).mp h
    simpa [b] using this.2
  rw [e] at t
  exact g t

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem raw_anchor {z : Proposal V W path} (hz : z ∈ (P.U.proposals P.K).supp)
    {w : W} (h : mode z w = true) :
    ∃ a ∈ P.D.anchors, z.windows w = .inr a := by
  obtain ⟨e,_,h₁⟩ := (Pick.Law.mem_bind _ _).mp hz
  obtain ⟨u,_,h₂⟩ := (Pick.Law.mem_bind _ _).mp h₁
  obtain ⟨t,ht,rfl⟩ := (Pick.Law.mem_map _).mp h₂
  have m : t w ∈ Correction.support P.d P.D (P.U.center e w) := (Pick.mem_menus _).mp ht w
  rcases mem_disjSum.mp m with ⟨b,_,g⟩|⟨a,ma,g⟩
  · simp [mode,← g] at h
  exact ⟨a,ma,g.symm⟩

theorem final_anchor {q : State V W path} (hq : q ∈ P.finalState.supp)
    {w : W} (h : P.pending q w = true) :
    ∃ u ∈ P.D.ordinary ++ P.D.packet, q.raw.windows w = .inr u.a ∧
      ∀ i, retained i → q.label (P.U.slot w i) = tuple path u i := by
  obtain ⟨hz,c,k⟩ := P.walk_support (l := P.orderList) hq
  obtain ⟨a,m,e⟩ := P.raw_anchor hz (P.pending_raw h)
  obtain ⟨u,hu,rfl⟩ := (P.D.mem_anchors).mp m
  refine ⟨u,hu,e,?_⟩
  intro i r
  have n := P.pending_unchanged (q := q) (fun x hx => (c x hx).2) h r
  rw [k _ n,P.U.value_slot,e,Outcome.atPos]
  exact P.D.endAt_eq P.K.valid r hu

omit [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] in
theorem frozen_pending {q : State V W path} {w : W}
    (b : path = true) (h : mode q.raw w = true) : P.pending q w = true := by
  simp [pending,b,h]

theorem frozen_safe {q : State V W path} (hq : q ∈ P.finalState.supp) {x : V}
    (b : P.frozen q.raw x) (live : P.U.Live (P.pending q) x) :
    q.label x ∈ ranks P.d.H ∧ q.label x ∉ P.fixed.labels ∧ contactsAt P.s x = ∅ := by
  obtain ⟨p,w,i,rfl,h⟩ := b
  have m := P.frozen_pending (q := q) p h
  obtain ⟨u,hu,_,g⟩ := P.final_anchor hq m
  have t := (P.U.live_slot _ w i).mp live m
  have a : Legal path (P.d.H-1) (u.assets path) := P.K.valid.legal u hu
  have v := a.allowed (.anchor u.a u.b)
    (by simp [Row.assets,p])
  simp only [Asset.Allowed,if_pos p] at v
  have c : 45*(P.d.H-1) ≤ 100*tuple path u i ∧
      100*tuple path u i ≤ 55*(P.d.H-1) := by
    rcases t with r|⟨_,r⟩
    · simp [tuple,r,v.1,v.2.1]
    have n : i.val = 3 := by have : arity path = 4 := if_pos p; omega
    simp [tuple,n,v.2.2]
  rw [g i t]
  have z := P.d.h
  exact ⟨mem_ranks.mpr ⟨by omega,by omega⟩,P.fixed.avoid p _ c.1 c.2,
    P.order.free w i (Or.inl p)⟩

#print axioms frozen_safe
end Plan

end Cut.MixWeight
