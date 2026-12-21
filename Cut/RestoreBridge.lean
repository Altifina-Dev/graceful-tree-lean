import Cut.RestoreMoves

/-!
Repeated insertions into a shortened edge. A pair of successive triples
from each end translate both ends by the same amount. The middle length
is unchanged even when both ends change reference.
-/

namespace Cut.Restore.Signed
open Finset

def Anchor.label (a Q : ℤ) (p : Anchor) := a + (if p.high then Q else 0) + p.x

def step (p q : Anchor) (s : ℤ) :=
  (path p s ++ path (placed (p.x - 2*s)) (7*s)) ++
  (path q (3*s) ++ path (placed (q.x - 6*s)) (5*s))

def next (p : Anchor) (s : ℤ) := placed (p.x - 16*s)

def arms (p q : ℤ) : List Form :=
  [(0,1), (p,-1), (p,-2), (0,7), (p,-9), (p,-16),
   (0,3), (q,-3), (q,-6), (0,5), (q,-11), (q,-16)]

variable {L B : List Edge} {P F : Finset ℤ} {n I k : ℕ} {p q : Anchor} {s : ℤ}

private theorem arms_distinct (h : p.x ≠ q.x) : (arms p.x q.x).Nodup := by
  simp [arms, h]

private theorem forms (p q : Anchor) (s : ℤ) :
    (step p q s).map Edge.dst = (arms p.x q.x).map fun u => eval u s := by
  simp [step, path, arms, placed, eval]
  omega

private theorem next_mem (p q : Anchor) (s : ℤ) :
    (next p s).x ∈ (step p q s).map Edge.dst ∧ (next q s).x ∈ (step p q s).map Edge.dst := by
  rw [forms]
  constructor
  · exact List.mem_map.mpr ⟨(p.x,-16), by simp [arms], by simp [eval,next,placed]; omega⟩
  · exact List.mem_map.mpr ⟨(q.x,-16), by simp [arms], by simp [eval,next,placed]; omega⟩

private theorem step_ok (hp : Anchor.valid I p) (hq : Anchor.valid I q) (s : ℤ) :
    Block (step p q s) I :=
  ((path_ok hp _).join (path_ok (Or.inr rfl) _)).join ((path_ok hq _).join
    (path_ok (Or.inr rfl) _))

structure Middle (p q : Anchor) (n I : ℕ) : Prop where
  left : Anchor.valid I p
  right : Anchor.valid I q
  common : p.high = q.high
  ends : Ends p.x q.x n I
  close : mag (p.x - q.x) ≤ 2 * I
  divL : (4 : ℤ) ∣ p.x
  divR : (4 : ℤ) ∣ q.x

theorem Middle.old (hl : mag p.x ≤ I) (hr : mag q.x ≤ I) (ref : p.high = q.high)
    (pl : p.x ≠ 0) (pr : q.x ≠ 0) (different : p.x ≠ q.x)
    (dl : (4 : ℤ) ∣ p.x) (dr : (4 : ℤ) ∣ q.x) : Middle p q n I := by
  refine ⟨Or.inl hl, Or.inl hr, ref, ⟨pl, pr, different, ?_, ?_, Or.inr ?_⟩, ?_, dl, dr⟩
  · unfold ceiling; omega
  · unfold ceiling; omega
  · omega
  · unfold mag at *; omega

theorem Good.bridge (g : Good L P F n I) (bound : L.length ≤ n) (hf : F.card ≤ I)
    (m : Middle p q n I) :
    ∃ s, (4 : ℤ) ∣ s ∧ Extension L (step p q s) P F n I := by
  apply g.extend bound hf m.ends (arms p.x q.x) (arms_distinct m.ends.different)
    _ (step p q) (step_ok m.left m.right) (forms p q)
  simp [arms, mem_family]

theorem Good.fresh_depth (g : Good L P F n I) {x : ℤ} (hx : x ∈ L.map Edge.dst) :
    (I : ℤ) < mag x ∧ mag x ≤ ceiling n I ∧ mag x ∉ F := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact g.clean.depth (g.reserved _ he)

theorem Middle.advance (m : Middle p q n I) (h : Extension L (step p q s) P F n I) :
    Middle (next p s) (next q s) n I := by
  obtain ⟨hl, hr⟩ := next_mem p q s
  have hp := h.result.fresh_depth (x := (next p s).x) (by rw [List.map_append]; exact List.mem_append.mpr (Or.inr hl))
  have hq := h.result.fresh_depth (x := (next q s).x) (by rw [List.map_append]; exact List.mem_append.mpr (Or.inr hr))
  have diff : (next p s).x - (next q s).x = p.x - q.x := by simp [next, placed]
  have near := m.close
  have eq : (0 < (next p s).x ↔ 0 < (next q s).x) := by
    unfold mag at hp hq near
    omega
  have ne := m.ends.different
  have dl := m.divL
  have dr := m.divR
  refine ⟨Or.inr rfl, Or.inr rfl, ?_, ⟨?_, ?_, ?_, hp.2.1, hq.2.1, Or.inl eq⟩, diff ▸ near, ?_, ?_⟩
  · simp only [next,placed,mag,decide_eq_decide] at hp hq eq ⊢
    omega
  · unfold mag at hp; omega
  · unfold mag at hq; omega
  · omega
  · simp only [next,placed]; omega
  · simp only [next,placed]; omega

/-- All the edges created by an insertion except the final middle edge. -/
inductive Chain : ℕ → Anchor → Anchor → List Edge → Anchor → Anchor → Prop
  | nil (p q) : Chain 0 p q [] p q
  | cons {p q s k B u v} (h : (4 : ℤ) ∣ s)
      (rest : Chain k (next p s) (next q s) B u v) :
      Chain (k + 1) p q (step p q s ++ B) u v

theorem Chain.size {u v : Anchor} (h : Chain k p q B u v) : B.length = 12*k := by
  induction h with
  | nil => simp
  | cons h rest ih => simp [step, path, ih]; omega

theorem Chain.same {u v : Anchor} (h : Chain k p q B u v) : u.x - v.x = p.x - q.x := by
  induction h with
  | nil => rfl
  | cons h rest ih => simp only [next, placed] at ih; omega

theorem Chain.length_preserved {u v : Anchor} (h : Chain k p q B u v)
    (before : Middle p q n I) (after : Middle u v n I) (a Q : ℤ) :
    mag (u.label a Q - v.label a Q) = mag (p.label a Q - q.label a Q) := by
  unfold Anchor.label
  rw [before.common,after.common]
  exact congrArg mag (by have := h.same; omega)

theorem Good.chain (g : Good L P F n I) (bound : L.length + 12*k ≤ n) (hf : F.card ≤ I)
    (m : Middle p q n I) :
    ∃ B u v R, Chain k p q B u v ∧ Middle u v n I ∧ Good (L ++ B) R F n I ∧
      (∀ a Q, mag (u.label a Q - v.label a Q) = mag (p.label a Q - q.label a Q)) := by
  induction k generalizing L P p q with
  | zero => exact ⟨[], p, q, P, .nil _ _, m, by simpa, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, ext⟩ := g.bridge (by omega) hf m
    have budget : (L ++ step p q s).length + 12*k ≤ n := by simp [step,path]; omega
    obtain ⟨B, u, v, R, h, ha, res, _⟩ := ih ext.result budget (m.advance ext)
    have chain := Chain.cons hs h
    exact ⟨_, u, v, R, chain, ha, by rwa [← List.append_assoc], chain.length_preserved m ha⟩

#print axioms Good.chain

end Cut.Restore.Signed
