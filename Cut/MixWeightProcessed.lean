import Cut.MixWeightWalk

/-! All inputs of the decision at a vertex are fixed before it is
visited. Later decisions leave both that test and its result intact. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

theorem restore_replace {q : State V W path} {x y : V} (le : P.rank x ≤ P.rank y) (a : ℤ) :
    P.Restore (q.replace y a) x ↔ P.Restore q x := by
  rw [P.restore_iff,P.restore_iff]
  constructor
  · rintro ⟨w,i,rfl,b,c,h,m⟩
    have r : P.rank (P.first w) < P.rank (P.U.slot w i) := P.order.parent c w i b
    have n : P.first w ≠ y := fun e => (ne_of_lt (lt_of_lt_of_le r le)) (congrArg P.rank e)
    exact ⟨w,i,rfl,b,c,h,(mem_insert.mp m).resolve_left n⟩
  rintro ⟨w,i,rfl,b,c,h,m⟩
  exact ⟨w,i,rfl,b,c,h,mem_insert_of_mem m⟩

theorem live_replace {q : State V W path} {x y : V} (le : P.rank x ≤ P.rank y) (a : ℤ) :
    P.U.Live (P.pending (q.replace y a)) x ↔ P.U.Live (P.pending q) x := by
  by_cases b : P.U.Live (mode q.raw) x
  · exact iff_of_true (P.still_live b) (P.still_live b)
  simpa only [Restore,State.replace,b,not_false_eq_true,true_and] using
    P.restore_replace (q := q) le a

theorem safe_replace {q : State V W path} {x y : V} (le : P.rank x ≤ P.rank y)
    (n : ¬ P.frozen q.raw y) (a b : ℤ) :
    P.Safe (q.replace y a) x b ↔ P.Safe q x b := by
  have eq (z : V) (hz : z ∈ P.prev q.raw x) : (q.replace y a).label z = q.label z := by
    have ne : z ≠ y := by
      intro e
      subst z
      exact (mem_filter.mp hz).2.2.elim (not_lt.mpr le) n
    exact Function.update_of_ne ne _ _
  unfold Safe
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => ?_)))
  exact forall_congr' fun z => forall_congr' fun hz => by rw [eq z hz]

theorem need_replace {q : State V W path} {x y : V} (le : P.rank x ≤ P.rank y)
    (n : ¬ P.frozen q.raw y) (a : ℤ) :
    P.need (q.replace y a) x ↔ P.need q x := by
  unfold need
  rw [P.restore_replace le a,P.safe_replace le n]
  rfl

def Processed (q : State V W path) (x : V) :=
  (x ∈ q.changed ↔ P.need q x) ∧
  (¬ P.frozen q.raw x → P.U.Live (P.pending q) x → P.Safe q x (q.label x))

theorem step_new {q y : State V W path} {x : V} (h : y ∈ (P.step q x).supp)
    (n : x ∉ q.changed) (e : q.label x = P.U.value P.d.H q.raw x) : P.Processed y x := by
  rcases P.cases_step h with ⟨b,rfl⟩|⟨t,a,m,rfl⟩
  · refine ⟨iff_of_false n b,?_⟩
    intro g l
    rw [e]
    by_contra v
    exact b ⟨g,or_iff_not_imp_left.mpr fun k =>
      ⟨by by_contra z; exact k ⟨z,l⟩,v⟩⟩
  refine ⟨iff_of_true (mem_insert_self _ _) ((P.need_replace le_rfl t.1 a).mpr t),?_⟩
  intro _ _
  rw [P.safe_replace le_rfl t.1]
  simpa only [State.replace,Function.update_self] using P.palette_safe m

theorem step_old {q y : State V W path} {u x : V} (h : y ∈ (P.step q u).supp)
    (e : P.rank x < P.rank u) (b : P.Processed q x) : P.Processed y x := by
  rcases P.cases_step h with ⟨_,rfl⟩|⟨t,a,_,rfl⟩
  · exact b
  have ne : x ≠ u := fun h => (ne_of_lt e) (congrArg P.rank h)
  rw [Processed,P.need_replace e.le t.1 a,P.live_replace e.le a,P.safe_replace e.le t.1]
  simpa only [Processed,State.replace,Function.update_of_ne ne,mem_insert,ne,false_or] using b

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem processed {l : List V} (sorted : l.Pairwise (fun x y => P.rank y < P.rank x))
    {q : State V W path} (h : q ∈ (P.walk l).supp) (x : V) (m : x ∈ l) :
    P.Processed q x := by
  induction l generalizing q with
  | nil => contradiction
  | cons u t ih =>
    rw [walk,Pick.Law.mem_bind] at h
    obtain ⟨y,hy,hs⟩ := h
    obtain ⟨lower,rest⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp m with rfl|b
    · obtain ⟨_,inc,unchanged⟩ := P.walk_support hy
      have n : x ∉ y.changed := fun a => (lt_irrefl _) (lower _ (inc _ a).1)
      exact P.step_new hs n (unchanged _ n)
    exact P.step_old hs (lower _ b) (ih rest hy b)

theorem final_processed {q : State V W path} (h : q ∈ P.finalState.supp) (x : V) :
    P.Processed q x := P.processed P.order_sorted h x (P.order_all x)

#print axioms final_processed
end Plan

end Cut.MixWeight
