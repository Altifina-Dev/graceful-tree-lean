import Cut.MixInputRosterBand

/-! Scale choices for the copy family. A bounds the ratio of
the order to the number of supplied copies. Keep one twentieth
of that supply for each exchange role. -/
namespace Cut.MixCopies
open G57 MixSupply Slice MixOpen MixClose MixInput Finset Filter
open scoped Classical
noncomputable section

def width (c : ℕ) := 1024+2*c

def ratio (A d k c z : ℕ) :=
  rosterCost 0 c z (copyRate k) + 4*(A+d)*(1+2*k) + 12

def mesh (L c : ℕ) := 100000*L + rosterGrid L c

def sparsity (a L c t : ℕ) := t + 2*siteRate a L c

def cutoff (a L c d K A m : ℕ) :=
  3*a*L + 42*siteRate a L c + rosterOrder d 0 c + 8*c*(K+K*K) + 4*A*K + 2*m

variable {N S s h j K a L A d k c z t m : ℕ}

theorem widths (c : ℕ) :
    1024 ≤ width c ∧ 2 ∣ width c ∧ c ≤ width c := by unfold width; omega

theorem ratios (A d k c z : ℕ) :
    12 ≤ ratio A d k c z ∧ rosterCost 0 c z (copyRate k) ≤ ratio A d k c z ∧
    4*(A+d)*(1+2*k) ≤ ratio A d k c z := by unfold ratio; omega

theorem width_count (large : 40 ≤ s) (supply : N ≤ A*s) :
    N ≤ 40*A*(s/20) := by
  have cmp : s ≤ 40*(s/20) := by omega
  rw [Nat.mul_assoc,Nat.mul_left_comm 40]
  exact supply.trans (Nat.mul_le_mul_left A cmp)

theorem enough (pos : 0 < A) (supply : N ≤ A*s) (low : 4*(A+d)*(1+2*k) ≤ a)
    (room : a*S ≤ N) : S ≤ s := by
  have cmp : A ≤ 4*(A+d)*(1+2*k) :=
    (show A ≤ 4*(A+d) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right S (cmp.trans low)).trans
    (room.trans supply)) pos

theorem cost (low : 4*(A+d)*(1+2*k) ≤ a) (room : a*S ≤ N) (few : h ≤ S)
    (pay : j ≤ h+S*k) :
    4*A*(j+S*k) ≤ N ∧ 4*d*(j+S*k) ≤ N := by
  have cmp : j+S*k ≤ (1+2*k)*S := by
    rw [add_mul,one_mul,Nat.mul_assoc,Nat.mul_comm k S]
    omega
  have t := (Nat.mul_le_mul_right S low).trans room
  rw [Nat.mul_assoc (4*(A+d))] at t
  exact ⟨le_trans (Nat.mul_le_mul (by omega : 4*A ≤ 4*(A+d)) cmp) t,
    le_trans (Nat.mul_le_mul (by omega : 4*d ≤ 4*(A+d)) cmp) t⟩

theorem survives {u : ℕ} (pos : 0 < A) (large : 40 ≤ s) (supply : N ≤ A*s)
    (few : 4*A*(j+S*k) ≤ N) (small : 4*A*K ≤ N) (missing : u ≤ j+(S*k+K)) :
    9*(s/20)+1+u ≤ s := by
  have g : 4*A*u ≤ N+N := by
    apply le_trans (Nat.mul_le_mul_left _ missing)
    rw [← Nat.add_assoc,Nat.mul_add]
    exact Nat.add_le_add few small
  have v : 4*u ≤ s+s := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_add A s,Nat.mul_left_comm A 4,← Nat.mul_assoc]
    exact g.trans (Nat.add_le_add supply supply)) pos
  omega

#print axioms survives
#print axioms cost
end
end Cut.MixCopies
