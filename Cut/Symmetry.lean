import Cut.Port

/-! Explicit permutation systems for the triangle and the tetrahedron. -/

namespace Cut.Rotation

open Point List

def act (a b c d : Point) : Action
  | p => a
  | q => b
  | r => c
  | t => d

def three : List Edge := [(q,p),(r,q),(p,r)]
def six : List Edge := [(q,p),(r,p),(t,p),(r,q),(t,r),(q,t)]

def symmetric : List Action :=
  [id, act p r q t,
   act q p r t,
   act q r p t,
   act r p q t,
   act r q p t]

def even : List Action :=
  [id, act p r t q,
   act p t q r,
   act q p t r,
   act q r p t,
   act q t r p,
   act r p q t,
   act r q t p,
   act r t p q,
   act t p r q,
   act t q p r,
   act t r q p]

def base : Pot
  | p => 0
  | q => 1
  | r => 3
  | t => 7

def shift : Pot
  | p => 0
  | q => 1
  | r => 100
  | t => 10000

theorem three_complete : Complete three symmetric := by
  intro e he
  simp [three] at he
  rcases he with rfl | rfl | rfl <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem six_complete : Complete six even := by
  intro e he
  simp [six] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem three_release (u : Pot) :
    ∃ B : List Pot, ∀ e ∈ three, ((issue three symmetric u base).map (read e)).Perm
      (read e u :: B.map (read e)) :=
  remove_identity (e₀ := (q,p)) (es := three.tail) (ps := symmetric.tail)
    three_complete u base (by decide)

theorem six_release (u : Pot) :
    ∃ B : List Pot, ∀ e ∈ six, ((issue six even u base).map (read e)).Perm
      (read e u :: B.map (read e)) :=
  remove_identity (e₀ := (q,p)) (es := six.tail) (ps := even.tail) six_complete u base (by decide)

def bands (es : List Edge) :=
  es.flatMap fun i => (both es).map fun e => read e base * read i shift

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem distinct : (bands three).Nodup ∧ (bands six).Nodup := by decide

end Cut.Rotation

#print axioms Cut.Rotation.three_release
#print axioms Cut.Rotation.six_release
#print axioms Cut.Rotation.distinct
