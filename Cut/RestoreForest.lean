import Cut.RestoreBridge

/-!
A branch program fixes the incidence pattern before choosing any coordinates.
The five cases distinguish zero, ordinary multiples of four, new multiples of
four, their halves, and vertices where only terminal pairs remain.
-/

namespace Cut.Restore.Signed
open Finset

inductive Mode where
  | zero
  | regular
  | fresh
  | short
  | last

def Mode.closed : Mode → Mode
  | .fresh => .regular
  | .short => .last
  | m => m

/-- Only one of the two forests at a fork may request a half at the parent. -/
inductive Forest : Mode → Type
  | empty {m} : Forest m
  | fork {m} (a : Forest m.closed) (b : Forest m) : Forest m
  | seed (a : Forest .fresh) : Forest .zero
  | pair (a b : Forest .fresh) : Forest .regular
  | path (a b c : Forest .fresh) : Forest .regular
  | twins : Forest .last
  | half (a : Forest .short) : Forest .fresh
  | quarter (a : Forest .last) : Forest .short

def Forest.size : {m : Mode} → Forest m → ℕ
  | _, .empty => 0
  | _, .fork a b => a.size + b.size
  | _, .seed a => 1 + a.size
  | _, .pair a b => 2 + a.size + b.size
  | _, .path a b c => 3 + a.size + b.size + c.size
  | _, .twins => 2
  | _, .half a => 1 + a.size
  | _, .quarter a => 1 + a.size

def Mode.fits (p : Anchor) : Mode → Prop
  | .zero => p.x = 0
  | .regular => p.x ≠ 0 ∧ (4 : ℤ) ∣ p.x
  | .fresh => p.x ≠ 0 ∧ (4 : ℤ) ∣ p.x ∧ p = placed p.x
  | .short => p.x ≠ 0 ∧ (2 : ℤ) ∣ p.x ∧ p = placed p.x
  | .last => p.x ≠ 0

def Mode.needs (p : Anchor) (y : ℤ) : Mode → Prop
  | .fresh => 2 * y = p.x ∨ 4 * y = p.x
  | .short => 2 * y = p.x
  | _ => False

inductive Realized : {m : Mode} → Forest m → Anchor → List Edge → Prop
  | empty {m p} : Realized (Forest.empty (m := m)) p []
  | fork {m p} {a : Forest m.closed} {b : Forest m} {A B}
      (l : Realized a p A) (r : Realized b p B) : Realized (.fork a b) p (A ++ B)
  | seed {p s a A} (l : Realized a (placed s) A) :
      Realized (.seed a) p (singletonEdge p s ++ A)
  | pair {p : Anchor} {s a b A B} (l : Realized a (placed s) A)
      (r : Realized b (placed (p.x - s)) B) : Realized (.pair a b) p (pair p s ++ A ++ B)
  | path {p : Anchor} {s a b c A B C} (l : Realized a (placed s) A)
      (r : Realized b (placed (p.x - s)) B) (t : Realized c (placed (p.x - 2*s)) C) :
      Realized (.path a b c) p (path p s ++ A ++ B ++ C)
  | twins {p s} : Realized .twins p (pair p s)
  | half {p : Anchor} {y a A} (e : 2*y = p.x) (l : Realized a (placed y) A) :
      Realized (.half a) p (singletonEdge p y ++ A)
  | quarter {p : Anchor} {y a A} (e : 2*y = p.x) (l : Realized a (placed y) A) :
      Realized (.quarter a) p (singletonEdge p y ++ A)

variable {m : Mode} {a : Forest m} {p : Anchor} {L B : List Edge}
    {P F R : Finset ℤ} {n I : ℕ}

theorem Realized.size (x : Realized a p L) : L.length = a.size := by
  induction x <;> simp_all [Forest.size, singletonEdge, Signed.pair, Signed.path] <;> omega

structure Ready (m : Mode) (p : Anchor) (L : List Edge) (P : Finset ℤ) (n I : ℕ) : Prop where
  source : Anchor.valid I p
  bound : mag p.x ≤ ceiling n I
  fits : m.fits p
  tickets : ∀ y, m.needs p y → ticket L P y

theorem Ready.closed (h : Ready m p L P n I) : Ready m.closed p L P n I := by
  refine ⟨h.source, h.bound, ?_, ?_⟩
  · have := h.fits
    cases m
    · exact this
    · exact this
    · exact ⟨this.1, this.2.1⟩
    · exact this.1
    · exact this
  · cases m <;> simp [Mode.closed, Mode.needs]

theorem Ready.old (hp : mag p.x ≤ I) (div : (4 : ℤ) ∣ p.x) :
    Ready (if p.x = 0 then .zero else .regular) p L P n I := by
  refine ⟨Or.inl hp, by unfold ceiling; omega, ?_, ?_⟩
  · split <;> simp [Mode.fits, *]
  · split <;> simp [Mode.needs]

/-- Every ticket except the possible halves at the program root survives. -/
def independent (m : Mode) (p : Anchor) (y : ℤ) :=
  ∀ z, mag z = mag y → ¬ m.needs p z

def Keeps (m : Mode) (p : Anchor) (L : List Edge) (P : Finset ℤ) (B : List Edge) (R : Finset ℤ) :=
  ∀ y, ticket L P y → independent m p y → ticket B R y

theorem Keeps.closed (h : Keeps m.closed p L P B R) (y : ℤ) (t : ticket L P y) :
    ticket B R y := h y t (by cases m <;> simp [independent, Mode.closed, Mode.needs])

theorem Extension.tickets (h : Extension L B P F n I) (y : ℤ) (t : ticket L P y) :
    ticket (L ++ B) (P ∪ (B.map Edge.dst).toFinset) y :=
  ⟨marks_mono subset_union_left t.1, h.keep t.1 t.2⟩

theorem Extension.ready (h : Extension L B P F n I) (g : Good L P F n I)
    {x : ℤ} (hx : x ∈ B.map Edge.dst) (div : (4 : ℤ) ∣ x) :
    Ready .fresh (placed x) (L ++ B) (P ∪ (B.map Edge.dst).toFinset) n I := by
  have hp := h.result.fresh_depth (x := x) (by rw [List.map_append]; exact List.mem_append.mpr (Or.inr hx))
  exact ⟨Or.inr rfl, hp.2.1, ⟨by change x ≠ 0; unfold mag at hp; omega, div, rfl⟩,
    fun _ e => h.reserve g hx e⟩

private theorem need_factor {x y : ℤ} (h : Mode.fresh.needs (placed x) y) :
    ∃ k ∈ factors, k * mag x = 4 * mag y := by
  change 2*y = x ∨ 4*y = x at h
  rcases h with h | h
  · exact ⟨2, by decide, by unfold mag; omega⟩
  · exact ⟨1, by decide, by unfold mag; omega⟩

theorem Extension.new_needs (h : Extension L B P F n I) {x y : ℤ} (hx : x ∈ B.map Edge.dst)
    (t : ticket L P y) : independent .fresh (placed x) y := by
  intro z eq need
  obtain ⟨k, hk, e⟩ := need_factor need
  rw [eq] at e
  exact disjoint_left.mp h.disjoint t.1 (e ▸ member_mark (List.mem_toFinset.mpr hx) hk)

theorem Extension.other (h : Extension L B P F n I) {x z y : ℤ} (hx : x ∈ B.map Edge.dst)
    (hz : z ∈ B.map Edge.dst) (ne : x ≠ z) (need : Mode.fresh.needs (placed z) y) :
    independent .fresh (placed x) y := by
  intro w eq bad
  obtain ⟨k, hk, e⟩ := need_factor bad
  rw [eq] at e
  obtain ⟨j, hj, e'⟩ := need_factor need
  exact ne (h.result.clean.separate x (mem_union_right _ (List.mem_toFinset.mpr hx))
    z (mem_union_right _ (List.mem_toFinset.mpr hz)) k hk j hj (e.trans e'.symm)).1

#print axioms Extension.ready
#print axioms Realized.size

end Cut.Restore.Signed
