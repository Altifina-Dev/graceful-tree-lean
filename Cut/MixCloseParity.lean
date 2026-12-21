import Cut.MixCloseUnused

/-!
For a path the parity constraint concerns the odd-degree vertices.
For leaves, adding the full label sum transfers it to the even
degrees. The factor below lets the same saved-vertex argument
handle both cases.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def aim (path : Bool) (S M : ℕ) : ℤ :=
  if path then ∑ d ∈ bills S M, d else 0

variable {T : Tree}

def Board.score (B : Board T) (path : Bool) (X : ℕ) :=
  ∑ x ∈ B.P, (factor T path x : ℤ) * B.actual X x

def Board.Parity (B : Board T) (path : Bool) (X S M : ℕ) :=
  B.score path X % 2 = aim path S M % 2

variable {B C : Board T} {path : Bool} {W : Finset (Window T)} {X S M d : ℕ}

theorem sum_mod {α : Type*} (P : Finset α) (f g : α → ℤ)
    (same : ∀ x ∈ P, f x%2 = g x%2) : (∑ x ∈ P, f x)%2 = (∑ x ∈ P, g x)%2 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P no ih =>
    have i := ih (fun y hy => same y (mem_insert_of_mem hy))
    have v := same x (mem_insert_self ..)
    rw [sum_insert no,sum_insert no]
    omega

theorem Board.Sound.incidence_mod (h : B.Sound X S M) :
    (∑ d ∈ B.paid, d)%2 = incidence T B.P (B.actual X)%2 := by
  rw [paid,sum_image h.1.lengths,incidence]
  apply sum_mod
  intro x _
  simp only [fee,actual,abs_eq_max_neg]
  omega

theorem Board.score_eq (B : Board T) (path : Bool) (X : ℕ) :
    B.score path X = mass T B.P (B.actual X) +
      (if path then 0 else ∑ x ∈ B.P, B.actual X x) := by
  cases path <;> simp [score,mass,factor,add_mul,sum_add_distrib]

theorem Saved.none {V : Finset T.V} (a : Saved B path X d V) (no : V = ∅)
    (ext : C.Extends B) (S M : ℕ) : C.Parity path X S M := by
  rcases a with ⟨_,rfl,h⟩|⟨x,e,_⟩
  · have eq := sum_mod C.P (fun x => (factor T false x : ℤ) * C.actual X x) (fun _ => 0)
    have z : ∀ x ∈ C.P, ((factor T false x:ℤ) * C.actual X x)%2 = 0%2 := by
      intro x _
      rw [Int.mul_emod]
      by_cases even : T.G.degree x % 2 = 0
      · obtain ⟨m,b⟩ := h x even
        rw [Board.actual,ext.2 m,b,mul_zero]
      have f : (factor T false x:ℤ)%2 = 0 := by
        simp only [factor,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one]
        omega
      rw [f,zero_mul]
    simpa [Board.Parity,Board.score,aim] using eq z
  · have m : x ∈ V := e.symm ▸ mem_singleton_self x
    rw [no] at m
    exact (notMem_empty _ m).elim

theorem pivot {x : T.V} (no : x ∉ B.P) (odd : factor T path x % 2 = 1)
    (X S M : ℕ) : ∃ bit : ℤ, (bit = 0 ∨ bit = 1) ∧
      ∀ z : ℤ, z%2 = bit → (B.put x z).Parity path X S M := by
  let bit := (aim path S M - B.score path X - X)%2
  refine ⟨bit,by unfold bit; omega,?_⟩
  intro z hz
  have eq : (B.put x z).score path X = (factor T path x:ℤ) * (z+X) + B.score path X := by
    change (∑ y ∈ insert x B.P, (factor T path y : ℤ) * (B.put x z).actual X y) = _
    rw [sum_insert no,Board.actual,Board.put_value]
    congr 1
    exact sum_congr rfl fun y hy => by rw [Board.actual,(Board.put_extends no z).2 hy]; rfl
  have mul : ((factor T path x:ℤ) * (z+X))%2 = (z+X)%2 := by
    rw [Int.mul_emod,show (factor T path x:ℤ)%2 = 1 by omega,one_mul]
    omega
  rw [Board.Parity,eq]
  unfold bit at hz
  omega

#print axioms Saved.none
#print axioms pivot

end
end Cut.MixClose
