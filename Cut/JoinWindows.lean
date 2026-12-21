import Cut.JoinBands

/-!
Windows before the outer anchors. Each full window contains Q
consecutive disjoint subintervals of one common length. Counting by
grid units controls how many earlier positions can interfere.
-/

namespace Cut.Join.Grid

variable {a b d q L Q i j x y P : ℕ}

theorem packed {xs : List ℕ} (h : xs.Pairwise (separated d)) (hd : 0 < d)
    (bounds : ∀ x ∈ xs, a ≤ x ∧ x ≤ a+b) :
    d*xs.length ≤ b+d := by
  let f := fun x => (x-a)/d
  have step {x y : ℕ} (hx : a ≤ x) (le : x+d ≤ y) : f x < f y := by
    have := Nat.div_le_div_right (c := d) (show (x-a)+d ≤ y-a by omega)
    rw [Nat.add_div_right _ hd] at this
    exact this
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply h.imp_of_mem
    intro x y hx hy hs
    rcases hs with le | le
    · exact (step (bounds _ hx).1 le).ne
    · exact (step (bounds _ hy).1 le).ne'
  have sub : xs.map f ⊆ List.range (b/d+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := (bounds x hx).2
    exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show x-a ≤ b by omega)))
  have ht := (nd.subperm sub).length_le
  rw [List.length_map,List.length_range] at ht
  have := Nat.mul_le_mul_left d ht
  rw [Nat.mul_succ] at this
  have := Nat.mul_div_le b d
  omega

def stride (L Q q : ℕ) := q/(4*L*Q)

def windowStart (P L Q q j i : ℕ) :=
  P + ((2*L+2*j)*q)/(2*L)+1 + i*stride L Q q

def inWindow (L q j x : ℕ) :=
  (2*L+2*j)*q < 2*L*x ∧ 2*L*x < (2*L+2*j+1)*q

theorem subinterval (hl : 0 < L) (hi : i < Q)
    (h₁ : windowStart P L Q q j i ≤ x)
    (h₂ : x < windowStart P L Q q j i + stride L Q q) :
    P ≤ x ∧ inWindow L q j (x-P) := by
  unfold windowStart at h₁ h₂
  let n := (2*L+2*j)*q
  have hm := Nat.mul_le_mul_right (stride L Q q) (show i+1 ≤ Q from hi)
  rw [Nat.succ_mul] at hm
  have pos := Nat.zero_le (((2*L+2*j)*q)/(2*L))
  have u : x-P ≤ n/(2*L) + Q*stride L Q q := by unfold n; omega
  have lo : n/(2*L)+1 ≤ x-P := by unfold n; omega
  refine ⟨by omega,(Nat.lt_mul_div_succ n (show 0 < 2*L by omega)).trans_le
    (Nat.mul_le_mul_left _ lo),?_⟩
  have le := Nat.mul_le_mul_left (2*L) u
  rw [Nat.mul_add] at le
  have l := Nat.mul_div_le n (2*L)
  have s : 2*(2*L*(Q*stride L Q q)) ≤ q := by
    rw [show 2*(2*L*(Q*stride L Q q)) = (4*L*Q)*stride L Q q by ring]
    exact Nat.mul_div_le _ _
  have hp : 0 < q := by
    by_contra hn
    have : q = 0 := by omega
    simp [this,stride] at h₂ h₁
    omega
  rw [Nat.add_mul (2*L+2*j),Nat.one_mul]
  change 2*L*(x-P) < n+q
  omega

namespace inWindow

theorem above (h : inWindow L q j x) : q < x := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2*L)
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans_lt h.1

theorem bounded (h : inWindow L q j x) (hl : 0 < L) (hj : j ≤ L*L) : x ≤ (L+2)*q := by
  have h₁ : 2*L+2*j+1 ≤ 2*L*(L+2) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*L by omega)
  rw [← Nat.mul_assoc]
  exact h.2.le.trans (Nat.mul_le_mul_right _ h₁)

theorem ordered (h : inWindow L q j x) (h' : inWindow L q i y) (lt : j < i) : x < y := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2*L)
  exact h.2.trans ((Nat.mul_le_mul_right q (show 2*L+2*j+1 ≤ 2*L+2*i by omega)).trans_lt h'.1)

theorem next (h : inWindow L q j x) (h' : inWindow L q (j+1) y) : L*(y-x) ≤ 2*q := by
  have ha := h.1
  have hb := h'.2
  rw [show 2*L+2*(j+1)+1 = (2*L+2*j)+3 by omega,Nat.add_mul] at hb
  rw [Nat.mul_assoc 2] at ha hb
  rw [Nat.mul_sub]
  omega

theorem first (h : inWindow L q 0 x) : L*(x-q) ≤ q := by
  have ht := h.2
  simp only [Nat.mul_zero,Nat.add_zero,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at ht
  rw [Nat.mul_sub]
  omega

end inWindow

#print axioms packed
#print axioms subinterval
#print axioms inWindow.next

end Cut.Join.Grid
