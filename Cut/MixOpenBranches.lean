import Cut.MixOpenTracks

/-!
The selected paths contribute enough early branches for every
separate payment, not just for the full scan. Count the paths
whose starts precede h/8, including the first one.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

def evenAt (T : Tree) (z : ℕ → T.V) (L x : ℕ) := dot T z (x/L) (2*(x%L))
def oddAt (T : Tree) (z : ℕ → T.V) (L x : ℕ) := dot T z (x/L) (2*(x%L)+1)

noncomputable def branches (T : Tree) (z : ℕ → T.V) (L t : ℕ) :=
  (range (L*t)).filter (fun x => 0 < x%L ∧ 3 ≤ T.G.degree (evenAt T z L x))

variable {T : Tree} {H : Finset T.V} {L G D t : ℕ} {z : ℕ → T.V}

theorem split_index {x : ℕ} (a : x < L*t) (large : 1024 ≤ L) :
    x/L < t ∧ x%L < L :=
  ⟨(Nat.div_lt_iff_lt_mul (by omega : 0 < L)).mpr (by rw [Nat.mul_comm]; exact a),
    Nat.mod_lt _ (by omega)⟩

theorem computed {i j : ℕ} (h : j < L) :
    (L*i+j)/L = i ∧ (L*i+j)%L = j := by
  rw [Nat.mul_add_div (by omega : 0 < L),Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

namespace Tracks
variable (a : Tracks T H L G D t z)
include a

theorem supply : Scan.Supply L G (L*t) (branches T z L t) := by
  refine ⟨a.big,a.gap,filter_subset _ _,?_⟩
  intro h lo hi
  have large := a.big
  have pos : 0 < 8*L := by omega
  let c := h/(8*L)+1
  have le : c ≤ t := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [show t*(8*L) = 8*(L*t) by ring]
    omega
  have below : 8*(L*(c-1)) ≤ h := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have top : h < 8*(L*c) := by
    rw [← Nat.mul_assoc,Nat.mul_comm]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) pos
  choose! J many early using fun (i : ℕ) (m : i < t) => (a.route _ m).early
  let f (i j : ℕ) := L*i+j/2
  let q (i) := (J i).image (f i)
  have coord (i) (mi : i < t) (j) (mj : j ∈ J i) :
      f i j / L = i ∧ f i j % L = j/2 := by
    have := early i mi j mj
    exact computed (by omega)
  have dis : (range c : Set ℕ).PairwiseDisjoint q := by
    intro i mi k mk ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,m,e⟩ := mem_image.mp hx
    obtain ⟨l,n,r⟩ := mem_image.mp hy
    have s := (coord i ((mem_range.mp mi).trans_le le) _ m).1
    have p := (coord k ((mem_range.mp mk).trans_le le) _ n).1
    rw [e] at s
    rw [r] at p
    exact ne (s.symm.trans p)
  let A := (branches T z L t).filter (fun x => 4*x ≤ h)
  have sub : (range c).biUnion q ⊆ A := by
    intro x hx
    obtain ⟨i,mi,v⟩ := mem_biUnion.mp hx
    obtain ⟨j,m,rfl⟩ := mem_image.mp v
    have low := mem_range.mp mi
    have sm := low.trans_le le
    have lim := Nat.mul_le_mul_left L (show i+1 ≤ t from sm)
    rw [Nat.mul_succ] at lim
    obtain ⟨positive,even,bound,degree⟩ := early i sm j m
    obtain ⟨u,v⟩ := coord i sm j m
    have tiny := Nat.mul_le_mul_left L (show i ≤ c-1 by omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩,?_⟩
    · unfold f
      omega
    · omega
    · rw [evenAt,u,v,show 2*(j/2) = j by omega]
      exact degree
    unfold f
    omega
  have count : (∑ _i ∈ range c, 10000*G) ≤ ((range c).biUnion q).card := by
    rw [card_biUnion dis]
    apply sum_le_sum
    intro i mi
    have sm := (mem_range.mp mi).trans_le le
    have inj : Set.InjOn (f i) (J i) := by
      intro j mj k mk eq
      have := early i sm j mj
      have := early i sm k mk
      unfold f at eq
      omega
    exact (many i sm).trans (card_image_of_injOn inj).symm.le
  rw [sum_const,card_range,smul_eq_mul] at count
  apply le_trans _ (Nat.mul_le_mul_left L (count.trans (card_le_card sub)))
  have cmp := Nat.mul_le_mul_left G top.le
  rw [show 500*G*h = 500*(G*h) by ring,
    show L*(c*(10000*G)) = 10000*(G*(L*c)) by ring]
  rw [Nat.mul_left_comm G 8] at cmp
  omega

end Tracks

#print axioms Tracks.supply

end Cut.MixOpen
