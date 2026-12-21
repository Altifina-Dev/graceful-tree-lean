import Cut.MixCloseSubtract

/-!
The unused local labels and unused positive lengths. The opening
paid every length exceeding M and occupied both exterior strips.
In original coordinates the sums of the two full intervals agree.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def ranks (X S M : ℕ) := Icc (-(X:ℤ)) ((M:ℤ)+S-X)
def bills (S M : ℕ) := Icc (1:ℤ) ((M:ℤ)+S)

variable {T : Tree}

def Board.labelsLeft (B : Board T) (X S M : ℕ) := ranks X S M \ B.labels
def Board.feesLeft (B : Board T) (S M : ℕ) := bills S M \ B.paid
def Board.actual (B : Board T) (X : ℕ) (v : T.V) := B.p v + X
def Board.Long (B : Board T) (M : ℕ) :=
  ∀ d : ℤ, 4*(M:ℤ) < 5*d → d ≤ M → d ∈ B.paid

variable {B : Board T} {path : Bool} {W : Finset (Window T)} {X S M : ℕ}

theorem ranks_size (X S M : ℕ) : (ranks X S M).card = M+S+1 := by
  rw [ranks,Int.card_Icc]
  omega

theorem bills_size (S M : ℕ) : (bills S M).card = M+S := by
  rw [bills,Int.card_Icc]
  omega

theorem sum_intervals (X S M : ℕ) :
    (∑ x ∈ ranks X S M, (x + (X:ℤ))) = ∑ d ∈ bills S M, d := by
  have eq : (ranks X S M).image (fun x => x+(X:ℤ)) = insert 0 (bills S M) := by
    ext d
    rw [mem_image,mem_insert]
    simp only [ranks,bills,mem_Icc]
    constructor
    · rintro ⟨x,h,rfl⟩
      omega
    · intro h
      exact ⟨d-X,by omega,by omega⟩
  have inj : Set.InjOn (fun x => x+(X:ℤ)) (ranks X S M) := by
    intro i _ j _ e
    exact add_right_cancel e
  have no : (0:ℤ) ∉ bills S M := by simp [bills]
  have aux := sum_image (f := fun x => x) inj
  rw [eq,sum_insert no,zero_add] at aux
  exact aux.symm

theorem Board.Sound.in_labels (h : B.Sound X S M) : B.labels ⊆ ranks X S M := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_Icc.mpr (h.1.range _ hx)

theorem Board.Sound.in_fees (h : B.Sound X S M) : B.paid ⊆ bills S M := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨a,nr,b⟩ := mem_arcs.mp hx
  have := h.1.range _ a
  have := h.1.range _ b
  have ne : B.p x ≠ B.p (T.R.parent x) :=
    fun e => (T.R.adj_parent nr).ne (h.1.labels a b e)
  rw [bills,mem_Icc,fee,abs_eq_max_neg]
  omega

theorem Board.Sound.left_label (h : B.Sound X S M) {x : ℤ} (m : x ∈ B.labelsLeft X S M) :
    1 ≤ x ∧ x ≤ M := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have := mem_Icc.mp a
  by_cases lo : x < 0
  · exact (b (h.1.lower _ this.1 lo)).elim
  by_cases hi : (M:ℤ) < x
  · exact (b (h.1.upper _ hi this.2)).elim
  have := h.2
  have : x ≠ 0 := by rintro rfl; contradiction
  omega

theorem Board.Sound.left_fee (h : B.Sound X S M) (long : B.Long M)
    {d : ℤ} (m : d ∈ B.feesLeft S M) : 1 ≤ d ∧ 5*d ≤ 4*(M:ℤ) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have := mem_Icc.mp a
  refine ⟨this.1,le_of_not_gt fun big => ?_⟩
  by_cases hi : (M:ℤ) < d
  · exact b (h.1.covers _ hi this.2)
  exact b (long _ big (not_lt.mp hi))

theorem Pending.left_sizes (a : Pending B path W) (h : B.Sound X S M)
    (size : T.size = M+S+1) (full : B.P ∪ holes path W = univ) :
    (B.labelsLeft X S M).card = arity path * W.card ∧
    (B.feesLeft S M).card = steps path * W.card := by
  obtain ⟨u,v,_⟩ := a.counts (f := fun _ => 0) full (by simp)
  rw [Board.labelsLeft,Board.feesLeft,card_sdiff_of_subset h.in_labels,
    card_sdiff_of_subset h.in_fees,ranks_size,bills_size,Board.labels,Board.paid,
    card_image_of_injOn h.1.labels,card_image_of_injOn h.1.lengths]
  omega

theorem Board.Sound.sum_labels (h : B.Sound X S M) :
    (∑ x ∈ B.labelsLeft X S M, (x + (X:ℤ))) + (∑ v ∈ B.P, B.actual X v) =
      ∑ d ∈ bills S M, d := by
  have eq := sum_sdiff h.in_labels (f := fun x => x+(X:ℤ))
  rw [sum_intervals,labels,sum_image h.1.labels] at eq
  exact eq

theorem Board.Sound.sum_fees (h : B.Sound X S M) :
    (∑ d ∈ B.feesLeft S M, d) + (∑ d ∈ B.paid, d) = ∑ d ∈ bills S M, d :=
  sum_sdiff h.in_fees

#print axioms Pending.left_sizes
#print axioms Board.Sound.sum_labels

end
end Cut.MixClose
