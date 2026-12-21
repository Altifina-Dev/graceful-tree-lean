import Cut.MixWeightCdf

/-!
The first rank of a trade has side false. Side true receives the
opposite transition. Both new mobile lengths are the same, since
each vertex originally faced a complementary neighbor.
-/

noncomputable section
namespace Cut.MixWeight

open Finset

inductive Trade
  | u | bar | v
  deriving DecidableEq

namespace Trade

def rank (A : Trade) (H : ℤ) (i : Bool) (n : ℤ) := match A, i with
  | .u, false => n/6
  | .u, true => n/12
  | .bar, false => H-1-n/6
  | .bar, true => H-1-n/12
  | .v, false => n/8
  | .v, true => n/24

def before (A : Trade) (H : ℤ) (i : Bool) (n : ℤ) :=
  |H-1-A.rank H i n-A.rank H i n|

def after (A : Trade) (H : ℤ) (n : ℤ) :=
  |H-1-A.rank H false n-A.rank H true n|

def oldCode (A : Trade) (i : Bool) : ℤ := match A, i with
  | .u, false | .bar, false => 3
  | .u, true | .bar, true => 6
  | .v, false => 4
  | .v, true => 12

def newCode : Trade → ℤ
  | .u | .bar => 4
  | .v => 6

def Code (c : ℤ) := c = 3 ∨ c = 6 ∨ c = 4 ∨ c = 12

variable {H k n : ℤ}

theorem old_code (A : Trade) (i : Bool) : Code (A.oldCode i) := by
  cases A <;> cases i <;> simp [Code,oldCode]

theorem new_code (A : Trade) : Code A.newCode := by cases A <;> simp [Code,newCode]

theorem fits (A : Trade) (i : Bool) (m : n ∈ samples H) : A.rank H i n ∈ ranks H := by
  rw [mem_samples] at m
  rw [mem_ranks]
  cases A <;> cases i <;> simp only [rank] <;> omega

theorem updated (A : Trade) (H n : ℤ) (i : Bool) :
    |H-1-A.rank H i n-A.rank H (!i) n| = A.after H n := by
  cases i
  · rfl
  · unfold after
    rw [sub_right_comm]
    rfl

theorem old_close (A : Trade) (H n : ℤ) (i : Bool) :
    |A.before H i n - fold H (A.oldCode i) n| ≤ 1 := by
  cases A <;> cases i <;> simp only [before,rank,fold,oldCode,abs_eq_max_neg] <;> omega

theorem new_close (A : Trade) (H n : ℤ) :
    |A.after H n - fold H A.newCode n| ≤ 1 := by
  cases A <;> simp only [after,rank,fold,newCode,abs_eq_max_neg] <;> omega

private theorem eq_below {f g : ℤ → ℤ} (e : ∀ n ∈ samples H, f n = g n) :
    below H f k = below H g k := by
  unfold below
  rw [filter_congr (fun n hn => by rw [e n hn] : ∀ n ∈ samples H, f n < k ↔ g n < k)]

theorem contact_u (p : Test H k) :
    below H (u.rank H true) k - below H (u.rank H false) k = G H k - 3*F H k := by
  change below H (fun n => n/12) k - below H (fun n => n/6) k = _
  rw [t_mass p,half_mass p]
  ring

theorem contact_bar (p : Test H k) :
    below H (bar.rank H true) k - below H (bar.rank H false) k = G H k - F H k := by
  have a : ∀ n ∈ samples H, bar.rank H false n = fold H 6 n := by
    intro n hn
    rw [mem_samples] at hn
    simp only [rank,fold,abs_eq_max_neg]
    omega
  have b : ∀ n ∈ samples H, bar.rank H true n = fold H 12 n := by
    intro n hn
    rw [mem_samples] at hn
    simp only [rank,fold,abs_eq_max_neg]
    omega
  rw [eq_below a,eq_below b,fold_six p,fold_twelve p]
  ring

#print axioms contact_u
#print axioms contact_bar
#print axioms old_close
#print axioms new_close

end Trade
end Cut.MixWeight
