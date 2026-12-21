import Cut.PathsStrip

/-!
Trial marks of an intermediate strip. The cost is computed before
moving any of them. A deficient moment is repaired by changing ranks
within the incoming X list.
-/

namespace Cut.Opening.Strip
open List Exchange

structure Trial where
  u : ℕ
  part : List ℕ
  keep : List ℕ

namespace Trial

def a (T : Trial) := T.part.length
def size (T : Trial) := T.keep.length + T.a

/-- In the trial list, the marks that may move are adjacent to the
cutoff u. The other marks are separated from the replacement window. -/
structure Valid (T : Trial) (p : Strip) (s : Boundary) : Prop where
  room : 17*T.a ≤ T.u
  enough : 2 ≤ T.a
  band : ∀ i ∈ T.part, T.u ≤ i ∧ i ≤ T.u+2*T.a
  sub : T.part ⊆ p.x
  kept : T.keep ⊆ p.x
  distinct : (s.held ++ T.keep ++ T.part).Nodup
  clear : ∀ i ∈ s.held ++ T.keep, i < T.u-13*T.a ∨ T.u ≤ i
  fresh : ∀ i ∈ s.x, i < T.u-13*T.a
  holes : Opening.holes (s.x ++ p.x) (T.u-13*T.a) (T.u-T.a) ≤ T.a
  cost :
    let b := p.step s (T.keep ++ T.part)
    7*((T.a : ℤ)*T.a) ≤ -excess b.x b.y b.sums (b.held ++ b.active) ∧
      -excess b.x b.y b.sums (b.held ++ b.active) ≤ 9*((T.a : ℤ)*T.a)
  early : p.births ≤ T.a
  before : T.u-T.a < p.cutoff
  late : ∀ i ∈ p.x, p.cutoff ≤ i → i ∈ T.keep

/-- Replacement data visible to the following strip. -/
structure Choice (T : Trial) (p : Strip) (s : Boundary) (moved : List ℕ) : Prop where
  size : moved.length = T.a
  band : ∀ i ∈ moved, T.u-13*T.a ≤ i ∧ i ≤ T.u-T.a
  marked : p.Marked (T.keep ++ moved)
  distinct : (s.held ++ (T.keep ++ moved)).Nodup
  target : (p.step s (T.keep ++ moved)).balanced

theorem Valid.choose {T : Trial} {p : Strip} {s : Boundary} (h : T.Valid p s) :
    ∃ moved, T.Choice p s moved := by
  let b := p.step s (T.keep ++ T.part)
  let c := (-excess b.x b.y b.sums (b.held ++ b.active)).toNat
  have hc := h.cost
  change 7*((T.a : ℤ)*T.a) ≤ -excess b.x b.y b.sums (b.held ++ b.active) ∧
    -excess b.x b.y b.sums (b.held ++ b.active) ≤ 9*((T.a : ℤ)*T.a) at hc
  have hc' : 7*(T.a*T.a) ≤ c ∧ c ≤ 9*(T.a*T.a) := by
    have e : (T.a : ℤ)*T.a = ↑(T.a*T.a : ℕ) := by simp
    rw [e] at hc
    unfold c
    omega
  have eq : 2*(s.x ++ p.x).sum+2*(s.y ++ p.y).sum+c =
      (s.sums ++ p.z).sum+(s.held ++ T.keep ++ T.part).sum := by
    have lo : 0 ≤ -excess b.x b.y b.sums (b.held ++ b.active) :=
      le_trans (by positivity) hc.1
    unfold c
    simp only [b,step,append_assoc,excess] at lo ⊢
    omega
  obtain ⟨m,hm,hsub,hband,hd,hz⟩ := move_marks h.room h.enough rfl h.band
    h.distinct.of_append_left h.clear h.holes hc' eq
  rw [append_assoc] at hd
  rw [append_assoc s.held] at hz
  refine ⟨m,hm,hband,⟨hd.of_append_right,?_,?_,?_⟩,hd,hz⟩
  · intro i hi
    rcases mem_append.mp hi with hi | hi
    · exact h.kept hi
    rcases mem_append.mp (hsub hi) with hs | hp
    · have := h.fresh _ hs
      have := hband _ hi
      omega
    · exact hp
  · have eq' : m.filter (· < p.cutoff) = m := filter_eq_self.mpr (by
      intro i hi
      exact decide_eq_true (lt_of_le_of_lt (hband i hi).2 h.before))
    rw [filter_append,eq',length_append,hm]
    exact h.early.trans (Nat.le_add_left _ _)
  · intro i hi hcut
    exact mem_append_left _ (h.late i hi hcut)

#print axioms Valid.choose

end Trial
end Cut.Opening.Strip
