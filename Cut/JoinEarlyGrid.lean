import Cut.JoinEarly

/-!
The skeleton before adding any paths. We reserve all the sums of
skeleton edges, including edges whose chains will have interior
vertices. This keeps the list of exclusions independent of lengths.
-/

namespace Cut.Join.Grid

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}

structure Parameters (p : SkeletonShape m) (K J B E h g W Q : ℕ) : Prop where
  root : p.Rooted
  size : 3 ≤ m
  bands : Bands K J B E h
  start : 0 < K
  gap : 0 < g
  windows : 5 ≤ W
  short : Q = 3*W*W
  high : Q < h
  space : 10000*g*(Q+K+10) ≤ E
  unit : Sites.needed W Q g ≤ B*B

namespace Parameters

variable (a : Parameters p K J B E h g W Q)
include a

theorem wide : g ≤ E := by
  have := a.space
  have := Nat.le_mul_of_pos_right (10000*g) (show 0 < Q+K+10 by omega)
  omega

theorem outer_gap : g ≤ B*B := by
  have hb := a.bands.unit
  have pos := a.bands.large
  have := Nat.le_mul_of_pos_left E (show 0 < 2000000*J by omega)
  have := a.wide
  have := a.gap
  exact le_trans (show g ≤ B by omega) (Nat.le_mul_of_pos_left _ (by omega))

theorem enough : 2*(W*W+2)+10 < Q := by
  have := Nat.mul_le_mul a.windows a.windows
  rw [a.short,Nat.mul_assoc]
  omega

theorem long : Q < K*h := a.high.trans_le (Nat.le_mul_of_pos_left _ a.start)

end Parameters

namespace Initial

variable (I : Initial L p K J B E h g N)

def origin := h*h+h+2+I.shift
def outerCoord := move I.z I.v (B*B) I.δ
def relative (s : Bool) (x : Principal m) := if s then E*I.z x else I.outerCoord x
def base (s : Bool) := if s then b₀ I.d I.l + q₀ I.d I.l + I.r else I.origin
def rank (s : Bool) (x : Principal m) := I.base s + I.relative s x
def nodes (s : Bool) := half I.side s
def children (s : Bool) := descend I.parent (I.nodes s)
noncomputable def reserved (s : Bool) (b : Bool) :=
  if b then (I.children s).toList.map (fun x => I.rank s x + I.rank s (I.parent x))
  else (I.nodes s).toList.map (I.rank s)

def kid := child p I.parent

def q (i : Fin m) := I.outerCoord (I.kid i)

theorem mem_nodes {s : Bool} {x : Principal m} : x ∈ I.nodes s ↔ I.side x = s := by
  simp [nodes,half]

theorem mem_children {s : Bool} {x : Principal m} :
    x ∈ I.children s ↔ I.side x = s ∧ I.parent x ≠ x := by
  rw [children,descend,mem_filter,mem_nodes]

theorem kid_info {i : Fin m} (hi : i ≠ I.cut) :
    I.parent (I.kid i) ≠ I.kid i ∧ I.side (I.kid i) = I.side (some i) ∧
    I.side (I.kid i) = I.side (p i) := by
  have hn := (I.roots.edge i hi).1
  have e := I.selected.toDivision.same hi
  unfold kid
  rcases orientation I.roots i hi with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h',h]
  · exact ⟨hn.symm,rfl,e⟩
  · exact ⟨hn,e.symm,rfl⟩

theorem ordered (s : Bool) : Spaced I.side I.parent (if s then E else B*B) (I.relative s) := by
  cases s
  · exact I.spaced
  · exact scaled I.coords E

theorem reserved_order (s b : Bool) :
    (I.reserved s b).Pairwise (separated (if s then E else B*B)) := by
  cases b
  · simp only [reserved,Bool.false_eq_true,if_false]
    apply List.pairwise_map.mpr
    apply (nodup_toList _).pairwise_of_forall_ne
    intro x hx y hy hn
    have e := (I.mem_nodes.mp (mem_toList.mp hx)).trans (I.mem_nodes.mp (mem_toList.mp hy)).symm
    have := (I.ordered s).vertices x y e hn
    unfold rank separated at *
    omega
  · simp only [reserved,if_true]
    apply List.pairwise_map.mpr
    apply (nodup_toList _).pairwise_of_forall_ne
    intro x hx y hy hn
    obtain ⟨sx,nx⟩ := I.mem_children.mp (mem_toList.mp hx)
    obtain ⟨sy,ny⟩ := I.mem_children.mp (mem_toList.mp hy)
    have := (I.ordered s).edges x y (sx.trans sy.symm) hn nx ny
    unfold rank separated at *
    omega

theorem reserved_mem {x : Principal m} {s : Bool} (hx : I.side x = s) :
    I.rank s x ∈ I.reserved s false := by
  exact List.mem_map_of_mem (mem_toList.mpr (I.mem_nodes.mpr hx))

theorem reserved_length (s b : Bool) : (I.reserved s b).length ≤ m+1 := by
  have bound (X : Finset (Principal m)) : X.card ≤ m+1 := by
    simpa using card_le_univ X
  unfold reserved
  split <;> rw [List.length_map,length_toList] <;> exact bound _

theorem lower_reserved (s b : Bool) : ∀ t ∈ I.reserved s b,
    (if b then 2*I.base s else I.base s) ≤ t := by
  intro t ht
  unfold reserved at ht
  split at ht <;> rename_i h' <;>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht <;> simp [h',rank]
  omega

theorem outerBound (hm : 3 ≤ m) (x : Principal m) :
    I.outerCoord x ≤ 11*(B*B)*m := by
  have lo := small_coordinate I.coords hm (B*B) x
  have hi := I.moved
  rw [Nat.mul_assoc 3] at lo
  rw [Nat.mul_assoc 11]
  unfold outerCoord move
  split
  · rw [Nat.mul_assoc 10]
    omega
  · omega

theorem childLower {i : Fin m} (hn : i ≠ I.cut) :
    I.outerCoord (I.parent (I.kid i)) + B*B ≤ I.q i :=
  I.spaced.order _ (I.kid_info hn).1

#print axioms reserved_order
#print axioms outerBound
#print axioms childLower

end Initial

end Cut.Join.Grid
