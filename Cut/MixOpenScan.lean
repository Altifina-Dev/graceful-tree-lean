import Cut.MixOpenCenters

/-!
Forest scan. After processing x left vertices and y right depths
the next unpaid deficit is x+y. A separate payment has its two
coordinates in E. Both path boundaries and skipped right depths
are paid this way, including the last path boundary.
-/

namespace Cut.MixOpen.Scan
open Finset
open scoped Classical

abbrev Pair := ℕ × ℕ
def total (e : Pair) := e.1 + e.2
def targets (E : Finset Pair) := E.image Prod.snd
def prefixAt (E : Finset Pair) (h : ℕ) := E.filter (fun e => total e < h)

def Spaced (G : ℕ) (E : Finset Pair) :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2+G ≤ f.2 ∨ f.2+G ≤ e.2

structure Claims (L G : ℕ) (B : Finset ℕ) (E : Finset Pair) : Prop where
  first : ∀ e ∈ E, L ≤ total e
  branches : ∀ e ∈ E, e.1 ∈ B
  early : ∀ e ∈ E, 3*e.1 ≤ e.2
  once : Set.InjOn Prod.fst (E : Set Pair)
  spaced : Spaced G E
  few : ∀ h, L*(prefixAt E h).card ≤ 10*h

def atLeft (L i y : ℕ) : Finset Pair :=
  if (i+1)%L = 0 then {(i,y)} else {(i,y),(i+1,y)}

def path (L x : ℕ) (r : ℕ → ℕ) := (range x).biUnion (fun i => atLeft L i (r i))

def entries (x : ℕ) (r : ℕ → ℕ) := (range x).image r

structure State (L G : ℕ) (B : Finset ℕ) (x y : ℕ) (E : Finset Pair)
    (r : ℕ → ℕ) : Prop extends Claims L G B E where
  ahead : x ≤ y
  old : ∀ i < x, r i + x ≤ y+i
  order : ∀ i j, i < j → j < x → r i < r j
  fill : range y ⊆ entries x r ∪ targets E
  fresh : Disjoint (entries x r) (targets E)
  paid : (path L x r ∪ E).image total = range (x+y)
  unique : Set.InjOn total (path L x r ∪ E : Finset Pair)
  count : E.card ≤ x/L + (y-x)

structure Supply (L G X : ℕ) (B : Finset ℕ) : Prop where
  large : 1024 ≤ L
  gap : 1 ≤ G
  sub : B ⊆ range X
  enough : ∀ h, L ≤ h → h ≤ 3*X →
    500*G*h ≤ L*(B.filter (fun u => 4*u ≤ h)).card

variable {L G X x y h : ℕ} {B : Finset ℕ} {E : Finset Pair} {r : ℕ → ℕ}

theorem mem_target {z : ℕ} : z ∈ targets E ↔ ∃ e ∈ E, e.2 = z := mem_image

theorem mem_before {e : Pair} : e ∈ prefixAt E h ↔ e ∈ E ∧ total e < h := mem_filter

theorem State.start (L G : ℕ) (B : Finset ℕ) : State L G B 0 0 ∅ id := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,le_rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [prefixAt,Spaced,path,targets,entries]

theorem State.before (s : State L G B x y E r) {e : Pair} (m : e ∈ E) :
    total e < x+y :=
  mem_range.mp (s.paid ▸ mem_image_of_mem total (mem_union_right (path L x r) m))

theorem State.size (s : State L G B x y E r) : L*E.card ≤ 10*(x+y) := by
  have eq : prefixAt E (x+y) = E := filter_true_of_mem (fun _ m => s.before m)
  rw [← eq]
  exact s.few _

theorem State.skips (s : State L G B x y E r) : y ≤ x + E.card := by
  have cmp := (card_le_card s.fill).trans (card_union_le _ _)
  rw [card_range] at cmp
  exact cmp.trans (Nat.add_le_add (card_image_le.trans (card_range _).le) card_image_le)

theorem State.limits (s : State L G B x y E r) (large : 1024 ≤ L) :
    100*y ≤ 51*(x+y) ∧ 100*E.card ≤ x+y ∧ 2*y ≤ 3*x := by
  have := s.skips
  have cmp := (Nat.mul_le_mul_right _ large).trans s.size
  omega

theorem State.room (s : State L G B x y E r) (large : 1024 ≤ L) (hx : x < X) :
    x+y+1 ≤ 3*X := by
  have := s.limits large
  omega

theorem State.time (s : State L G B x y E r) (large : 1024 ≤ L)
    (event : y ∈ targets E ∨ (x+1)%L = 0) : L ≤ x+y ∧ 4*y < 3*(x+y) := by
  have := s.limits large
  have := s.ahead
  suffices v : L ≤ x+y by omega
  rcases event with m|m
  · obtain ⟨e,he,rfl⟩ := mem_target.mp m
    exact (s.first _ he).trans (s.before he).le
  have d := Nat.dvd_of_mod_eq_zero m
  have := Nat.le_of_dvd (by omega : 0 < x+1) d
  omega

#print axioms State.time

end Cut.MixOpen.Scan
