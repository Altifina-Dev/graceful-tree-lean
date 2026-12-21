import Cut.MixCloseLegal
import Cut.MixCloseFill

/-!
When all vertices are placed, shift back to the original interval.
Distinct charged child indices then give the rainbow edge condition.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B : Board T} {X S M : ℕ}

theorem Board.Sound.graceful (h : B.Sound X S M) (size : T.size = M+S+1)
    (full : B.P = univ) : Graceful T.G := by
  have inside (x : T.V) : x ∈ B.P := by rw [full]; exact mem_univ x
  have bound (x : T.V) : 0 ≤ B.actual X x ∧ B.actual X x < T.size := by
    have := h.1.range x (inside x)
    unfold actual
    omega
  let f (x : T.V) : Fin T.size := ⟨(B.actual X x).toNat,by have := bound x; omega⟩
  have label (x : T.V) : ((f x).val : ℤ) = B.actual X x := Int.toNat_of_nonneg (bound x).1
  have inj : Function.Injective f := by
    intro x y e
    have t : B.actual X x = B.actual X y := by rw [← label,← label,e]
    exact h.1.labels (inside x) (inside y) (add_right_cancel t)
  have bi : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by rw [Fintype.card_fin]; rfl⟩
  let g : Label T.V := Equiv.ofBijective f bi
  refine ⟨g,realizes_of_differences (T.based.graph ▸ T.R.isTree) g ?_⟩
  have idx (x y : T.V) (a : T.G.Adj x y) :
      ∃ i ∈ arcs T.R B.P, s(x,y) = s(i,T.R.parent i) ∧
        ((((g x).val:ℤ)-(g y).val).natAbs:ℤ) = fee T B.p i := by
    change ∃ i ∈ _, _ ∧ ((((f x).val:ℤ)-(f y).val).natAbs:ℤ) = _
    rw [label,label]
    obtain ⟨ne,t|t⟩ := T.neighbors.mp a
    · refine ⟨x,mem_arcs.mpr ⟨inside x,T.R.ne_root ne t,inside _⟩,by rw [t],?_⟩
      simp only [fee,t,actual,abs_eq_max_neg]
      omega
    · refine ⟨y,mem_arcs.mpr ⟨inside y,T.R.ne_root ne.symm t,inside _⟩,by rw [t,Sym2.eq_swap],?_⟩
      simp only [fee,t,actual,abs_eq_max_neg]
      omega
  intro x y u v a b eq
  obtain ⟨i,hi,ei,fi⟩ := idx x y a
  obtain ⟨j,hj,ej,fj⟩ := idx u v b
  rw [ei,ej,h.1.lengths hi hj (fi.symm.trans ((congrArg Int.ofNat eq).trans fj))]

#print axioms Board.Sound.graceful

end
end Cut.MixClose
