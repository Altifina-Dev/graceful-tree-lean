import Cut.CompressInterface
import G57.SkeletonChains
import Cut.RootPaths

/-!
A link is the old edge from a child to its retained parent,
with the omitted interior listed upwards. A collection of links
will include one trivial edge at the root for counting.
-/

namespace Cut.Compress

open G57 List

variable {V : Type*}

def Up (p : V → V) (x : V) : List V → Prop
  | [] => True
  | y :: ys => p y = ys.headD x ∧ Up p x ys

structure Link (V : Type*) where
  bot : V
  top : V
  via : List V

namespace Link

def route (l : Link V) := l.bot :: l.via
def direct (v w : V) : Link V := ⟨v,w,[]⟩
def plain (p : V → V) (x : V) := direct x (p x)

def Safe (p : V → V) (B : Finset V) (l : Link V) :=
  Up p l.top l.route ∧ 12 ∣ l.via.length ∧
    (l.via ≠ [] → l.top ∉ B ∧ l.bot ∉ B)

theorem plain_safe (p : V → V) (B : Finset V) (x : V) : Safe p B (plain p x) :=
  ⟨⟨rfl,trivial⟩,dvd_zero _,fun h => (h rfl).elim⟩

theorem plain_route (p : V → V) (x : V) : (plain p x).route = [x] := rfl
theorem plain_top (p : V → V) (x : V) : (plain p x).top = p x := rfl
theorem plain_bot (p : V → V) (x : V) : (plain p x).bot = x := rfl

end Link

variable {p : V → V} {v x : V} {xs ys : List V}

theorem Up.split : Up p x (xs ++ ys) ↔ Up p (ys.headD x) xs ∧ Up p x ys := by
  induction xs with
  | nil => simp [Up]
  | cons y xs ih =>
    rw [cons_append,Up,ih,Up]
    have eq : (xs ++ ys).headD x = xs.headD (ys.headD x) := by cases xs <;> rfl
    rw [eq,and_assoc]

theorem Up.parent (a : Up p x xs) {z : V} (h : z ∈ xs) :
    p z ∈ x :: xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases mem_cons.mp h with rfl | hz
    · rw [a.1]
      cases ys <;> simp
    · have := ih a.2 hz
      simp only [mem_cons] at this ⊢
      tauto

theorem Up.ancestor (a : Up p x xs) :
    p^[xs.length] (xs.headD x) = x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [length_cons,headD_cons,Function.iterate_succ_apply,a.1]
    exact ih a.2

theorem Link.lower {R : Rooting V} {B : Finset V} {l : Link V}
    (h : l.Safe R.parent B) (ne : l.bot ≠ R.root) :
    R.depth l.top < R.depth l.bot := by
  have eq : R.parent^[l.route.length] l.bot = l.top := h.1.ancestor
  rw [← eq]
  exact R.depth_lt ne (Nat.succ_pos _)

theorem Up.color {R : Rooting V} {χ : V → Bool} (h : Up R.parent x xs)
    (col : Proper R χ) (out : R.root ∉ xs) :
    χ x = (Bool.not)^[xs.length] (χ (xs.headD x)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [length_cons,headD_cons,Function.iterate_succ_apply]
    have ne : y ≠ R.root := fun he => out (mem_cons.mpr (Or.inl he.symm))
    rw [← col y ne,h.1]
    exact ih h.2 (fun hm => out (mem_cons_of_mem _ hm))

theorem Link.flip {R : Rooting V} {B : Finset V} {l : Link V} {χ : V → Bool}
    (h : l.Safe R.parent B) (col : Proper R χ) (out : R.root ∉ l.route) :
    χ l.top = !(χ l.bot) := by
  have inv (n : ℕ) (b : Bool) : (Bool.not)^[12*n] b = b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ, Nat.add_comm,Function.iterate_add_apply,ih]
      cases b <;> rfl
  obtain ⟨k,e⟩ := h.2.1
  rw [h.1.color col out,route,length_cons,headD_cons,e,Function.iterate_succ_apply,inv]

#print axioms Link.flip

end Cut.Compress
