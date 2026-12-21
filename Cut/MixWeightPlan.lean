import Cut.MixWeightOrder

/-! A repair starts with a raw proposal. A change replaces a single
coordinate by a legal middle label and records the vertex. If a
pending leaf parent changes, its leaf must later be put back. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

structure Result (V W : Type*) where
  label : V → ℤ
  pending : W → Bool

structure State (V W : Type*) (path : Bool) where
  raw : Proposal V W path
  label : V → ℤ
  changed : Finset V

structure Plan (V J C W : Type*) [Fintype V] [DecidableEq V] [Fintype W] (path : Bool) where
  d : Draw
  D : Reserve path
  L : Layout V J C
  U : Windows L path W
  K : Correction d D (Fintype.card W)
  s : Finset (Edge V)
  rank : V → ℕ
  ω : ℝ
  others : ℕ
  nonneg : 0 ≤ ω
  small : ω ≤ 1
  regular : L.Regular d ω s others
  shape : U.Fits s
  order : U.Traversal s rank
  fixed : Fixed d.H d.R path

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def start (z : Proposal V W path) : State V W path :=
  ⟨z,P.U.value P.d.H z,∅⟩

def first (w : W) := P.U.slot w (Reserve.first path)

def pending (q : State V W path) (w : W) :=
  mode q.raw w && (path || decide (P.first w ∉ q.changed))

def result (q : State V W path) : Result V W := ⟨q.label,P.pending q⟩

def frozen (z : Proposal V W path) (x : V) := path = true ∧ P.U.Held (mode z) x

def Restore (q : State V W path) (x : V) :=
  ¬ P.U.Live (mode q.raw) x ∧ P.U.Live (P.pending q) x

def cap (x : V) :=
  if path then verticesAt P.s x else previous P.s P.rank x

def prev (z : Proposal V W path) (x : V) :=
  (P.cap x).filter (fun y => P.U.Live (mode z) y ∧
    (P.rank y < P.rank x ∨ P.frozen z y))

def forbidden := insert 0 P.fixed.bills

def Safe (q : State V W path) (x : V) (a : ℤ) :=
  a ∈ ranks P.d.H ∧ a ∉ P.fixed.labels ∧
    (∀ c ∈ contactsAt P.s x, c < a ∧ a-c ∉ P.fixed.bills) ∧
    ∀ y ∈ P.prev q.raw x, |a-q.label y| ∉ P.forbidden

def need (q : State V W path) (x : V) :=
  ¬ P.frozen q.raw x ∧
    (P.Restore q x ∨ (P.U.Live (mode q.raw) x ∧
      ¬ P.Safe q x (P.U.value P.d.H q.raw x)))

theorem cap_size (x : V) : (P.cap x).card ≤ 2 := by
  unfold cap
  split
  · next h => exact (Nat.le_add_right _ _).trans (P.order.narrow h x)
  next h => exact (P.order.leaf (Bool.eq_false_iff.mpr h) x).trans (by decide)

theorem prev_size (z : Proposal V W path) (x : V) : (P.prev z x).card ≤ 2 :=
  (card_filter_le _ _).trans (P.cap_size x)

theorem near {x : V} {c : ℤ} (h : c ∈ contactsAt P.s x) : 0 ≤ c ∧ c ≤ P.d.R := by
  have b : 0 ≤ c ∧ (c : ℝ) ≤ P.ω*P.d.R :=
    P.regular.small _ (mem_contactsAt.mp h)
  have r : 0 ≤ (P.d.R : ℝ) := by exact_mod_cast P.d.r
  have t := b.2.trans (mul_le_of_le_one_left r P.small)
  exact ⟨b.1,by exact_mod_cast t⟩

theorem pending_raw {q : State V W path} {w : W}
    (h : P.pending q w = true) : mode q.raw w = true := (Bool.and_eq_true _ _).mp h |>.1

theorem still_live {q : State V W path} {x : V} (h : P.U.Live (mode q.raw) x) :
    P.U.Live (P.pending q) x := fun w i e b => h w i e (P.pending_raw b)

theorem restore_iff {q : State V W path} {x : V} :
    P.Restore q x ↔ ∃ w i, P.U.slot w i = x ∧ i.val = 1 ∧ path = false ∧
      mode q.raw w = true ∧ P.first w ∈ q.changed := by
  constructor
  · rintro ⟨n,h⟩
    unfold Live at n
    push Not at n
    obtain ⟨w,i,e,m,b⟩ := n
    have k : P.pending q w ≠ true := fun a => b (h _ _ e a)
    simp [pending,m] at k
    have ni : i.val ≠ 0 := fun u => b (Or.inl u)
    have t : arity path = 2 := if_neg (by simp [k.1])
    have l : i.val < arity path := i.isLt
    exact ⟨w,i,e,by omega,k.1,m,k.2⟩
  rintro ⟨w,i,rfl,a,b,c,g⟩
  rw [Restore,P.U.live_slot,P.U.live_slot]
  simp [pending,b,c,g,retained,a]

#print axioms restore_iff
end Plan

end Cut.MixWeight
