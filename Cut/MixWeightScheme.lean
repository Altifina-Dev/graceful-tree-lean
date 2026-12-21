import Cut.MixWeightPoint
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
List one law per regular edge. Each traded supply contributes its
mobile neighbors and its possible contact. The remaining paired
edges and contacts occur only in the first two blocks of the list.
-/

noncomputable section
namespace Cut.MixWeight

open List

def totalAt (ls : List Law) (H k : ℤ) := (ls.map (Law.test H (cut k))).sum

theorem total_append (xs ys : List Law) (H k : ℤ) :
    totalAt (xs ++ ys) H k = totalAt xs H k + totalAt ys H k := by
  simp [totalAt]

theorem total_repeat (n : ℕ) (l : Law) (H k : ℤ) :
    totalAt (replicate n l) H k = n * l.test H (cut k) := by
  simp [totalAt,nsmul_eq_mul]

namespace Deal

def degree (D : Deal) (i : Bool) := if i then D.second else D.first
def touches (D : Deal) (i : Bool) := if i then D.other else D.contact

def batch (D : Deal) (i : Bool) (n : ℕ) (m : ℝ) :=
  replicate (n*D.degree i) (Law.moved D.trade i (intensity m n) false) ++
  replicate (n*(D.touches i).toNat) (Law.moved D.trade i (intensity m n) true)

variable (D : Deal) (i : Bool) {n : ℕ} {m : ℝ}

theorem batch_valid (a : Fits m n) : ∀ l ∈ D.batch i n m, l.Good := by
  intro l hl
  simp only [batch,mem_append,mem_replicate] at hl
  rcases hl with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact a.small

theorem batch_total (n : ℕ) (m : ℝ) (H k : ℤ) :
    totalAt (D.batch i n m) H k =
    (n*D.degree i : ℕ) * comp H k + (n*(D.touches i).toNat : ℕ) * base H (cut k) +
      n * D.added H k i (intensity m n) := by
  rw [batch,total_append,total_repeat,total_repeat]
  simp only [Law.test,Bool.false_eq_true,↓reduceIte,added,degree,touches,comp,Nat.cast_mul]
  cases i <;> cases D.contact <;> cases D.other <;>
    simp only [Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true,
      Nat.cast_zero,Nat.cast_one] <;> ring

def pair (n t : ℕ) (m : ℝ) := D.batch false n m ++ D.batch true t m

def neighbors (n t : ℕ) := n*D.first + t*D.second

def sites (n t : ℕ) := n*D.contact.toNat + t*D.other.toNat

theorem pair_total {n t : ℕ} (a : Fits m n) (b : Fits m t) (H k : ℤ) :
    totalAt (D.pair n t m) H k =
      D.neighbors n t * comp H k + D.sites n t * base H (cut k) + m*D.gain H k := by
  rw [pair,total_append,batch_total,batch_total,← D.chargeAt_eq H k a b]
  simp only [neighbors,sites,degree,touches,chargeAt,Bool.false_eq_true,↓reduceIte,
    Nat.cast_add]
  ring

theorem pair_valid {n t : ℕ} (a : Fits m n) (b : Fits m t) :
    ∀ l ∈ D.pair n t m, l.Good :=
  forall_mem_append.mpr ⟨D.batch_valid _ a,D.batch_valid _ b⟩

theorem pair_count (n t : ℕ) (m : ℝ) :
    (D.pair n t m).length = D.neighbors n t + D.sites n t := by
  simp only [pair,batch,length_append,length_replicate,neighbors,sites,degree,touches,
    Bool.false_eq_true,↓reduceIte]
  omega

end Deal

structure Scheme where
  T : Case
  unchanged : ℕ
  oldContacts : ℕ
  s : ℕ
  n : ℕ
  t : ℕ
  u : ℕ
  v : ℕ

namespace Scheme

variable (p : Scheme)

def paired := p.unchanged + p.T.I.neighbors p.n p.t + p.T.II.neighbors p.u p.v
def contacts := p.oldContacts + p.T.I.sites p.n p.t + p.T.II.sites p.u p.v

def list :=
  replicate p.unchanged Law.paired ++ replicate p.oldContacts Law.plain ++
    replicate p.s Law.separate ++ p.T.I.pair p.n p.t (p.T.massI p.s) ++
    p.T.II.pair p.u p.v (p.T.massII p.s)

structure Valid : Prop where
  ok : p.T.Valid
  first : Fits (p.T.massI p.s) p.n
  second : Fits (p.T.massI p.s) p.t
  third : Fits (p.T.massII p.s) p.u
  fourth : Fits (p.T.massII p.s) p.v

theorem size : p.list.length = p.paired + p.contacts + p.s := by
  simp only [list,length_append,length_replicate,paired,contacts,Deal.pair_count]
  omega

variable {p}

theorem Valid.all (h : p.Valid) : ∀ l ∈ p.list, l.Good := by
  unfold list
  refine forall_mem_append.mpr ⟨forall_mem_append.mpr ⟨?_,
    p.T.I.pair_valid h.first h.second⟩,p.T.II.pair_valid h.third h.fourth⟩
  intro l m
  simp only [mem_append,mem_replicate] at m
  rcases m with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩ <;> trivial

theorem Valid.ledger (h : p.Valid) (H k : ℤ) :
    totalAt p.list H k = p.T.ledger H k p.paired p.contacts p.s := by
  rw [list,total_append,total_append,total_append,total_append,
    total_repeat,total_repeat,total_repeat,
    Deal.pair_total _ h.first h.second,Deal.pair_total _ h.third h.fourth]
  simp only [Law.test,Case.ledger,paired,contacts,Nat.cast_add,comp,independent]
  ring

#print axioms Valid.ledger
#print axioms Valid.all

end Scheme
end Cut.MixWeight
