import Cut.RootSupply
import Cut.RootInterface

/-!
A short forest consists of sibling pairs and possibly one singleton
at each parent. Paired children exchange their lengths and the
singleton uses half of its parent's label.
-/

namespace Cut.Root

open List

inductive Forest (V : Type*) where
  | empty
  | half (x : V) (a : Forest V)
  | twins (x y : V) (a b more : Forest V)

namespace Forest

variable {V : Type*}

def verts : Forest V → List V
  | .empty => []
  | .half x a => x :: a.verts
  | .twins x y a b r => x :: y :: (a.verts ++ b.verts ++ r.verts)

def under (p : V → V) : V → Forest V → Prop
  | _, .empty => True
  | z, .half x a => p x = z ∧ a.under p x
  | z, .twins x y a b r =>
    p x = z ∧ p y = z ∧ a.under p x ∧ b.under p y ∧ r.under p z

def shallow : ℕ → Forest V → Prop
  | _, .empty => True
  | 0, .half .. => False
  | 0, .twins .. => False
  | n+1, .half _ a => a.shallow n
  | n+1, .twins _ _ a b r => a.shallow n ∧ b.shallow n ∧ r.shallow (n+1)

def pays (a : Forest V) (h : ℕ) (xs : List ℕ) :=
  ∀ (f : V → ℕ) (p : V → V) z, a.under p z → f z = h → a.verts.map f = xs →
    (a.verts.map (fun x => Nat.dist (f x) (f (p x)))).Perm xs

structure Grown (a : Forest V) (b h : ℕ) (us xs : List ℕ) : Prop where
  size : xs.length = a.verts.length
  bound : ∀ x ∈ xs, 0 < x ∧ x < h
  nd : (xs ++ us).Nodup
  preserves : Keeps us xs h b
  actual : a.pays h xs

def base (b : ℕ) := 2^(23+b)
def threshold (n b : ℕ) := 3^b * (2^23 * (300000*(n+1)+3))

structure Ready (us : List ℕ) (n b h : ℕ) : Prop where
  nd : us.Nodup
  mem : h ∈ us
  reserve : Hold h b us
  short : b ≤ 41
  high : threshold n b ≤ h
  div : base b ∣ h

def Growable (a : Forest V) :=
  ∀ {us n b h}, Ready us n b h → us.length+a.verts.length ≤ n → a.shallow b →
    ∃ xs, a.Grown b h us xs

variable {b n h : ℕ} {us : List ℕ}

theorem threshold_pos (n b : ℕ) : 0 < threshold n b := by
  unfold threshold
  positivity

theorem threshold_step (n b : ℕ) : threshold n (b+1) = 3*threshold n b := by
  unfold threshold
  rw [pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc]

theorem base_step (b : ℕ) : base (b+1) = 2*base b := by
  unfold base
  rw [← Nat.add_assoc,pow_succ,Nat.mul_comm]

theorem threshold_full {s : ℕ} (size : n+1 ≤ 100*s) : threshold n 41 ≤ factor*s := by
  unfold threshold factor
  omega

theorem threshold_trial (room : us.length ≤ n) : 3*(base b*need us)+3 ≤ threshold n (b+1) := by
  have le : 2^b ≤ 3^b := Nat.pow_le_pow_left (by decide) b
  rw [threshold_step,threshold,base,pow_add]
  have lt : 0 < 2^b := by positivity
  have hs : need us+1 ≤ 300000*(n+1)+3 := by unfold need; omega
  have := Nat.mul_le_mul le hs
  rw [Nat.mul_add _ _ 1,Nat.mul_one] at this
  linarith

theorem empty_ok : (Forest.empty (V := V)).Growable := by
  intro us n b h r _ _
  refine ⟨[],rfl,by simp,r.nd,?_,?_⟩
  · exact fun _ _ _ _ a _ => a
  · intro f p z _ _ he
    rw [← he]
    exact Perm.refl _

#print axioms threshold_trial

end Forest

end Cut.Root
