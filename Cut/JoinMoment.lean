import Cut.JoinWidth

/-!
The signed moment of the principal vertices. Each principal vertex has
one incident direction towards the chosen connection, including the
extra incidence at either root. Its coefficient is one minus its number
of children. The marked color is false in the outer opening and true in
the inner opening.
-/

namespace Cut.Join.Grid

open Finset G57

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height z : Principal m → ℕ}

def half (side : Principal m → Bool) (s : Bool) :=
  univ.filter (fun x => side x = s)

def descend (parent : Principal m → Principal m) (t : Finset (Principal m)) :=
  t.filter (fun x => parent x ≠ x)

def coefficient (parent : Principal m → Principal m) (x : Principal m) : ℤ :=
  1 - ((descend parent univ).filter (fun y => parent y = x)).card

def imbalance (side color : Principal m → Bool) (parent : Principal m → Principal m)
    (s : Bool) := ∑ x ∈ (half side s).filter (fun x => color x = s), coefficient parent x

def moment (side : Principal m → Bool) (parent : Principal m → Principal m)
    (s : Bool) (rank : Principal m → ℕ) :=
  ∑ x ∈ half side s, coefficient parent x * (rank x : ℤ)

theorem imbalance_bound (side color : Principal m → Bool)
    (parent : Principal m → Principal m) (s : Bool) :
    -(m:ℤ)-1 ≤ imbalance side color parent s ∧ imbalance side color parent s ≤ (m:ℤ)+1 := by
  let t := (half side s).filter (fun x => color x = s)
  let a := (descend parent univ).filter (fun y => parent y ∈ t)
  have he : imbalance side color parent s = (t.card : ℤ) - a.card := by
    unfold imbalance coefficient
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum,
      sum_card_fiberwise_eq_card_filter _ _ parent]
  have ht := card_le_univ t
  have ha := card_le_univ a
  rw [Fintype.card_option,Fintype.card_fin] at ht ha
  omega

variable (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut)

include hr hd in
theorem one_root (s : Bool) :
    ∃ r ∈ half side s, parent r = r ∧ descend parent (half side s) = (half side s).erase r := by
  have existsR : ∃ r, side r = s ∧ parent r = r := by
    by_cases h : side (some cut) = s
    · exact ⟨some cut,h,(hr.roots _).mpr (Or.inl rfl)⟩
    · have h' : side (p cut) = s := by
        have hne := hd.separated
        cases s <;> cases ha : side (some cut) <;> cases hb : side (p cut) <;>
          simp [ha,hb] at hne h ⊢
      exact ⟨p cut,h',(hr.roots _).mpr (Or.inr rfl)⟩
  obtain ⟨r,hs,he⟩ := existsR
  refine ⟨r,mem_filter.mpr ⟨mem_univ _,hs⟩,he,?_⟩
  ext x
  rw [descend,mem_filter,mem_erase]
  constructor
  · rintro ⟨hx,hne⟩
    exact ⟨by rintro rfl; contradiction,hx⟩
  · rintro ⟨hne,hx⟩
    refine ⟨hx,fun eq => ?_⟩
    have same := (mem_filter.mp hx).2.trans hs.symm
    have sep := hd.separated
    rcases (hr.roots _).mp eq with rfl | rfl <;>
      rcases (hr.roots _).mp he with rfl | rfl <;>
        first | exact hne rfl | exact sep same | exact sep same.symm

include hr in
theorem child_moment (s : Bool) (rank : Principal m → ℕ) :
    moment side parent s rank =
      (∑ x ∈ half side s, (rank x : ℤ)) -
      ∑ y ∈ descend parent (half side s), (rank (parent y) : ℤ) := by
  let kids := descend parent (half side s)
  have f (y) (hy : y ∈ kids) : parent y ∈ half side s :=
    mem_filter.mpr ⟨mem_univ _,(hr.same _).trans (mem_filter.mp (mem_filter.mp hy).1).2⟩
  rw [← sum_fiberwise_of_maps_to f (fun y => (rank (parent y) : ℤ)),← sum_sub_distrib]
  unfold moment
  apply Finset.sum_congr rfl
  intro x hx
  have he : kids.filter (fun y => parent y = x) =
      (descend parent univ).filter (fun y => parent y = x) := by
    ext y
    simp only [kids,descend,half,mem_filter,mem_univ,true_and]
    have := (mem_filter.mp hx).2
    rw [← hr.same y]
    by_cases h : parent y = x <;> simp [h,this]
  rw [he]
  have e := Finset.sum_congr (s₁ := (descend parent univ).filter (fun y => parent y = x))
    rfl (g := fun _ => (rank x : ℤ)) (f := fun y => (rank (parent y) : ℤ))
    (fun _ hy => by dsimp only; rw [(mem_filter.mp hy).2])
  rw [e,sum_const,nsmul_eq_mul,coefficient]
  ring

#print axioms imbalance_bound
#print axioms one_root
#print axioms child_moment

include hr hd in
theorem moment_formula (s : Bool) (start : ℕ) {unit : ℕ}
    (sp : Spaced side parent unit z) :
    moment side parent s (fun x => start + z x) =
      (start:ℤ) + (↑(∑ x ∈ half side s, span parent z x) : ℤ) := by
  obtain ⟨r,hm,hf,he⟩ := one_root hr hd s
  rw [child_moment hr,he,← add_sum_erase (half side s) (fun x => (↑(start + z x : ℕ) : ℤ)) hm]
  rw [sp.zero _ hf, Nat.add_zero,add_sub_assoc,← sum_sub_distrib,
    ← add_sum_erase (half side s) (span parent z) hm]
  have zero : span parent z r = 0 := by simp [span,hf]
  rw [zero,zero_add,Nat.cast_sum]
  apply congrArg ((start:ℤ) + ·)
  apply Finset.sum_congr rfl
  intro x hx
  rw [← he] at hx
  have hn : parent x ≠ x := (mem_filter.mp hx).2
  have := sp.order x hn
  unfold span
  omega

include hr hd in
theorem coefficient_sum (s : Bool) :
    ∑ x ∈ half side s, coefficient parent x = (1:ℤ) := by
  obtain ⟨r,hm,_,he⟩ := one_root hr hd s
  have h := child_moment hr s (fun _ => 1)
  rw [he] at h
  simp only [moment,Nat.cast_one,mul_one,sum_const,nsmul_eq_mul,card_erase_of_mem hm] at h
  have := card_pos.mpr (show (half side s).Nonempty from ⟨r,hm⟩)
  omega

#print axioms moment_formula
#print axioms coefficient_sum

/-- The exact principal moment identity and the grid now use the same
choice of the imbalance. No free scalar parameter is needed. -/
theorem outer_moment {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (S : TreeSkeleton T) (e : Fin m ≃ S.chains.Chain)
    {G B N K h : ℕ} (hm : 3 ≤ m) (hh : 3 ≤ h) (hb : 128 ≤ B) (order : Fintype.card V = N+1)
    (fit : Scale.Fits G B m N h) (hK : K ≤ G*B) :
    ∃ side color cut parent height z v k δ shift,
      Division (S.lengths e) (S.shape e) (K*h) side color cut ∧
      PairRoots (S.shape e) cut side parent height ∧ Coordinates side parent z ∧
      OuterLeaf side parent v ∧
      (∀ t, 512*(B*B) ≤ t → t ≤ 32*(B*B)*m →
        t*t ≤ 524288*(B*B) * prefixSpan side parent z v (B*B) t) ∧
      2 ≤ k ∧ 3 ∣ 2*k-1 ∧ h+B*m ≤ 64*k ∧ k ≤ 20*(h+B*m) ∧
      δ ≤ B*B*m ∧ shift ≤ 120*h ∧ Spaced side parent (B*B) (move z v (B*B) δ) ∧
      let Δ := imbalance side color parent false
      let rank := fun x => (h*h+h+2+shift) + move z v (B*B) δ x
      2 * moment side parent false rank = 2*(k:ℤ)*(k-1) + Δ*(Δ-1) := by
  obtain ⟨side,color,cut,parent,height,z,v,div,roots,grid,leaf,initial,choose⟩ :=
    outer_grid S e hm hh hb order fit hK
  obtain ⟨lo,hi⟩ := imbalance_bound side color parent false
  obtain ⟨k,δ,shift,hk,hp,lb,ub,le,hs,sp,eq⟩ := choose _ lo hi
  refine ⟨side,color,cut,parent,height,z,v,k,δ,shift,div,roots,grid,leaf,initial,hk,hp,
    lb,ub,le,hs,sp,?_⟩
  dsimp only
  rw [moment_formula roots div _ _ sp]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact eq

#print axioms outer_moment

end Cut.Join.Grid
