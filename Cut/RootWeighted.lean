import Cut.RootAttached

/-!
Sort by the weight of the short forests on the three potential
cut vertices. Only the first third of the list will ever use
small parameters. Each such weight is at most four times the
integer part of the mean number of vertices per block.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*}

namespace Block

def lows (w : Block V) := [w.b,w.d,w.f]
def tail (w : Block V) := [w.b,w.c,w.d,w.e,w.f,w.g]
def runway (w : Block V) := w.pre ++ [w.a]

theorem group (w : Block V) : w.nodes = w.runway ++ w.tail := by
  simp [nodes,runway,tail,back]

theorem lows_weight (w : Block V) (a : V → Forest V) : weight a w.lows ≤ weight a w.nodes := by
  rw [nodes,weight_append]
  simp only [back,lows,weight,flatMap_cons,length_append]
  omega

end Block

def Ranked (a : V → Forest V) (ws : List (Block V)) :=
  ws.Pairwise (fun b c => weight a b.lows ≤ weight a c.lows)

theorem weight_order (a : V → Forest V) (ws : List (Block V)) :
    ∃ vs, vs.Perm ws ∧ Ranked a vs := by
  let le := fun b c : Block V => decide (weight a b.lows ≤ weight a c.lows)
  refine ⟨_,mergeSort_perm ws le,?_⟩
  have tr : ∀ b c d, le b c = true → le c d = true → le b d = true := by
    simp [le]
    exact fun _ _ _ => Nat.le_trans
  have tot : ∀ b c, (le b c || le c b) = true := by
    simp [le]
    exact fun _ _ => Nat.le_total _ _
  simpa [le,Ranked] using sorted_mergeSort tr tot ws

theorem weight_min {a : V → Forest V} {ws : List (Block V)} {n : ℕ}
    (h : ∀ w ∈ ws, n ≤ weight a w.lows) :
    n*ws.length ≤ weight a (ws.flatMap Block.nodes) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hl,hh⟩ := forall_mem_cons.mp h
    rw [length_cons,Nat.mul_succ,flatMap_cons,weight_append]
    exact Nat.add_comm _ _ ▸ Nat.add_le_add (hl.trans (w.lows_weight a)) (ih hh)

theorem blocks_size (ws : List (Block V)) : (ws.flatMap Block.nodes).length = 14*ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [flatMap_cons,length_append,w.size,ih,length_cons,Nat.mul_succ,Nat.add_comm]

namespace Scaffold

variable {S : Scaffold V} {R : Rooting V} {a : V → Forest V} {s : ℕ}

def trio (S : Scaffold V) := [S.pilot,S.loan,S.top]
def rate (S : Scaffold V) (s : ℕ) := s / S.blocks.length

variable [Fintype V]

structure Plan (S : Scaffold V) (R : Rooting V) (a : V → Forest V) (s : ℕ) : Prop where
  valid : S.Valid R
  attach : Attached R S.core a
  total : S.core.length + weight a S.core + 1 = s

theorem Plan.small (h : Plan S R a s) :
    S.others.length + 14*S.blocks.length + 4 ≤ s := by
  have ht := h.total
  rw [core,length_append,blocks_size] at ht
  simp only [opening,length_cons,length_append,length_nil] at ht
  omega

omit [Fintype V] in
theorem positive (S : Scaffold V) : 0 < S.blocks.length := by simp [blocks]

theorem Plan.rate_floor (h : Plan S R a s) : 14 ≤ S.rate s :=
  (Nat.le_div_iff_mul_le S.positive).mpr (by have := h.small; omega)

omit [Fintype V] in
theorem scale (S : Scaffold V) (s i : ℕ) (hi : i ≤ S.blocks.length) :
    S.rate s * i ≤ s :=
  (Nat.mul_le_mul_left _ hi).trans (Nat.div_mul_le_self ..)

theorem Plan.little (h : Plan S R a s) {w : Block V} {ws done : List (Block V)}
    (pm : (done ++ w::ws).Perm S.blocks)
    (ord : Ranked a (w::ws)) (lg : done.length ≤ ws.length) :
    weight a w.lows ≤ 4*S.rate s := by
  have large := pm.length_eq
  rw [length_append,length_cons] at large
  have hw : weight a ((w::ws).flatMap Block.nodes) ≤ s := by
    have hc := h.total
    rw [core,weight_append,← weight_perm _ (pm.flatMap_right _),flatMap_append,weight_append] at hc
    omega
  have hm := weight_min (a := a) (ws := w::ws) (n := weight a w.lows)
    (forall_mem_cons.mpr ⟨le_rfl,(pairwise_cons.mp ord).1⟩)
  have he := Nat.mul_le_mul_left (weight a w.lows)
    (show S.blocks.length ≤ 2*(w::ws).length by rw [length_cons]; omega)
  rw [Nat.mul_left_comm] at he
  have hq : s < (S.rate s + 1)*S.blocks.length :=
    Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) S.positive
  have hf := Nat.mul_le_mul_right S.blocks.length h.rate_floor
  rw [Nat.add_mul,one_mul] at hq
  apply Nat.le_of_mul_le_mul_right _ S.positive
  rw [Nat.mul_assoc]
  omega

#print axioms Plan.little

end Scaffold
end Cut.Root
