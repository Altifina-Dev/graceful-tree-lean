import Cut.BurnStep

/-!
Repeated contraction with an explicit bound on the number of opened
rows. Blocked rows are kept as a list, so the exact permutation of the
starting matching is available to the final packet release.
-/

namespace Cut.Burn

open Fibers Tiles List

variable {m x : ℤ} {cap : ℕ} {D T U : Columns} {i : Fin 3} {a b u : Row}
    {L done alive blocked rest : List Row}

structure State (m : ℤ) (cap : ℕ) (L : List Row) (D T : Columns)
    (done alive blocked : List Row) : Prop where
  rows : L.Perm (blocked ++ alive)
  balanced : ∀ a ∈ done, a.Balanced
  target : ∀ c, (D c).Perm (T c ++ (alive ++ done).map (col c))
  opened : blocked.length + 2*cost m T ≤ cap
  size : ∀ c, 2 ≤ (T c).length ∧ (T c).length + cost m T ≤ cap

theorem Change.replace (e : Change T U a b u) (ha : alive.Perm (a :: b :: rest))
    (done : List Row) (c : Fin 3) :
    (T c ++ (alive ++ done).map (col c)).Perm
      (U c ++ (rest ++ u :: done).map (col c)) := by
  refine (((ha.append_right done).map (col c)).append_left _).trans ?_
  refine Perm.trans ?_ (((perm_middle (a := u) (l₁ := rest) (l₂ := done)).symm.map
    (col c)).append_left (U c))
  have h := (e c).append_right ((rest ++ done).map (col c))
  rw [append_assoc,append_assoc] at h
  exact h

namespace State

variable (h : State m cap L D T done alive blocked)
include h

theorem extract (ha : a ∈ L) (hb : b ∈ L) (na : a ∉ blocked.toFinset)
    (nb : b ∉ blocked.toFinset) (ne : a ≠ b) : ∃ rest, alive.Perm (a :: b :: rest) := by
  have ha' := (mem_append.mp (h.rows.subset ha)).resolve_left (fun hm => na (mem_toFinset.mpr hm))
  have hb' := (mem_append.mp (h.rows.subset hb)).resolve_left (fun hm => nb (mem_toFinset.mpr hm))
  exact split_packets (Q := [a,b]) (fun z hz => by
    rcases mem_cons.mp hz with rfl | hz
    · exact ha'
    · rwa [mem_singleton.mp hz]) (by simp [ne])

theorem advance (sp : Spares m L) (room : 2*(cap:ℤ) ≤ budget m)
    (bound : ∀ c, ∀ x ∈ D c, |x| ≤ m)
    (hit : x ∈ T i) (large : m/500 < |x|) :
    ∃ U done' alive' blocked', State m cap L D U done' alive' blocked' ∧ cost m U < cost m T := by
  have hx := bound i x ((h.target i).symm.subset (mem_append_left _ hit))
  have size := h.opened
  have cheap : 2*(blocked.toFinset.card:ℤ) ≤ budget m := by
    have := blocked.toFinset_card_le
    omega
  obtain ⟨j,k,a,b,ha,hb,na,nb,ne,ij,ik,jk,eq,sa,sb⟩ :=
    sp blocked.toFinset cheap i x large hx
  obtain ⟨rest,p⟩ := h.extract ha hb na nb ne
  obtain ⟨u,U,ub,ux,e⟩ := change hit ij ik jk eq
  have lt := e.decreases hx large sa sb ux
  refine ⟨U,u::done,rest,blocked ++ [a,b],⟨?_,?_,?_,?_,?_⟩,lt⟩
  · rw [append_assoc]
    exact h.rows.trans (p.append_left _)
  · exact forall_mem_cons.mpr ⟨ub,h.balanced⟩
  · exact fun c => (h.target c).trans (e.replace p done c)
  · rw [length_append]
    change blocked.length+2+2*cost m U ≤ cap
    omega
  · intro c
    rw [e.length c]
    have := h.size c
    omega

theorem finish (sp : Spares m L) (room : 2*(cap:ℤ) ≤ budget m)
    (bound : ∀ c, ∀ x ∈ D c, |x| ≤ m) :
    ∃ U done' alive' blocked', State m cap L D U done' alive' blocked' ∧
      ∀ c, ∀ x ∈ U c, |x| ≤ m/500 := by
  induction T using WellFounded.induction (measure (cost m)).wf generalizing done alive blocked with
  | h T ih =>
    by_cases small : ∀ c, ∀ x ∈ T c, |x| ≤ m/500
    · exact ⟨_,_,_,_,h,small⟩
    push_neg at small
    obtain ⟨i,x,hit,large⟩ := small
    obtain ⟨U,done',alive',blocked',h',lt⟩ := h.advance sp room bound hit large
    exact ih U lt h'

end State

#print axioms State.advance
#print axioms State.finish

end Cut.Burn
