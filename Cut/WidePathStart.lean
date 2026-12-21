import Cut.WidthRoots
import Cut.ScheduleJoin

/-!
For a path there is only one incidence at each end. Its endpoint
has local index k(k−1). If it is on X it needs two edges to the
mark, otherwise only one. We reserve the leftmost mark in either
case. The Boolean b records whether the endpoint is on X.
-/

namespace Cut.Join.One

open List Opening.Prepare Schedule

def base (k : ℕ) := k*(k-1)
def start (k n : ℕ) := base k + 5*n*k
def mark (k F : ℕ) := F-k
def U (k F : ℕ) := F+(k-1)
def V (F : ℕ) (b : Bool) := F-b.toNat

def used (k F : ℕ) (b : Bool) : Used :=
  if b then
    ⟨[base k,mark k F],[base k+1],[mark k F],
      [.cross (base k) (base k+1),.cross (mark k F) (base k+1)]⟩
  else
    ⟨[mark k F],[base k],[mark k F],[.cross (mark k F) (base k)]⟩

def distance (n : ℕ) := 1000000*n*n

def threshold (n R : ℕ) :=
  100 + 10*n + 4*distance n + 4*R + 10000*(n*n)*n + 40*speed n

structure Spec (n D R k F : ℕ) : Prop where
  size : Schedule.Size n D
  large : threshold n R ≤ k
  first : start k n ≤ F
  last : F ≤ start k n+2*k

variable {n D R k F : ℕ}

theorem square_id (hk : 2 ≤ k) :
    base k+k = k*k ∧ (k-2)*(k-2)+4*k = k*k+4 := by
  have := Nat.mul_le_mul_right k hk
  have : 4*k ≤ k*k+4 := by nlinarith
  unfold base
  rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
  omega

namespace Spec

variable (s : Spec n D R k F)
include s

theorem plenty : 100 ≤ k ∧ 2*distance n ≤ k ∧ 100000*n*n+2*R ≤ k/2 ∧
    16*(n*n) ≤ k ∧ n*n+3 ≤ k ∧ 10000*(n*n)*n ≤ k ∧ 40*speed n ≤ k ∧ 10*n ≤ k := by
  have := s.large
  unfold threshold distance at this
  unfold distance
  simp only [Nat.mul_assoc 100000,Nat.mul_assoc 1000000] at *
  omega

theorem room : base k+3*k ≤ F ∧ distance n ≤ k ∧ F ≤ 2*(k*k) ∧ k ≤ base k ∧
    (k-2)*(k-2)+(k-2) ≤ base k ∧ 8*k ≤ (k-2)*(k-2) := by
  obtain ⟨hk,hd,_,_,_,_,_,hn⟩ := s.plenty
  obtain ⟨hb,hs⟩ := square_id (show 2 ≤ k by omega)
  have := Nat.mul_le_mul_right k hk
  have l := Nat.mul_le_mul_right k s.size.large
  have u := Nat.mul_le_mul_right k hn
  have a := s.first
  have b := s.last
  unfold start at a b
  rw [Nat.mul_assoc] at u
  rw [Nat.mul_assoc 5] at a b
  omega

theorem placed (b : Bool) :
    Placed (U k F) (V F b) (2*k-1) k (used k F b).x (used k F b).y
      (used k F b).marks (used k F b).edges := by
  obtain ⟨a,_,_,l,_⟩ := s.room
  have := s.plenty.1
  cases b <;> constructor <;>
    simp [U,V,used,mark,Opening.Edge.payment,List.subset_def,Exchange.mem_interval_iff] <;> omega

theorem bottom (b : Bool) :
    Bottom (U k F) (V F b) k 0 (k-2) (used k F b).x (used k F b).y (used k F b).edges := by
  obtain ⟨a,_,_,l,hx,_⟩ := s.room
  have := s.plenty.1
  cases b <;> constructor <;>
    simp [U,V,used,mark,Opening.Prepare.first,Opening.Edge.payment] <;> omega

theorem top (b : Bool) (w : ℕ) :
    Top (U k F) (V F b) (2*k-1) k (b.toNat:ℤ)
      (Schedule.stop (U k F) (used k F b).x F w n (k-1)) 1
      (used k F b).x (used k F b).y (used k F b).marks (used k F b).edges := by
  obtain ⟨a,_,_,l,_⟩ := s.room
  have := s.plenty.1
  cases b <;> constructor <;> (try simp [U,V,used,mark,Schedule.stop]) <;> omega

theorem spacing (b : Bool) :
    Spacing 0 (distance n) (used k F b).x (used k F b).y (used k F b).edges := by
  obtain ⟨a,d,_,_,_⟩ := s.room
  apply of_pairwise Perm.rfl
  all_goals cases b <;>
    simp [used,Opening.Edge.payment,Grid.separated,mark] <;> omega

end Spec

theorem moment (hk : 2 ≤ k) (b : Bool) (F : ℕ) :
    let u := used k F b
    2*(Opening.weight u.x u.y u.marks u.edges +
      (u.edges.map Opening.Edge.correction).sum) =
      2*(k:ℤ)*(k-1)+(b.toNat:ℤ)*(b.toNat-1) := by
  have := (square_id hk).1
  cases b <;> simp [used,Opening.weight,Opening.Edge.indexSum,Opening.Edge.left,
    Opening.Edge.right,Opening.Edge.correction] <;> linarith

#print axioms Spec.placed
#print axioms Spec.bottom
#print axioms Spec.top
#print axioms Spec.spacing
#print axioms moment

end Cut.Join.One
