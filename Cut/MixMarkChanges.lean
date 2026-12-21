import Cut.MixMarkTally

/-!
Changing one draw can affect only its incident offers. For a
collection of marked assets we may count the suppliers backwards.
-/

namespace Cut.MixMark
open MixMenu Finset Pick
open scoped Classical
noncomputable section

variable {X Y R : Type*} [Fintype X] [DecidableEq R]
    {n : ℕ} (p : Book X Y R n) (c : Rates n)

def wins (x : p.State c) := univ.filter (fun a => p.win c a x)

theorem scheme_narrow {A B : Type*} [Fintype A] {d : ℕ} (s : Scheme A B n d) :
    Narrow d (fun x => univ.filter (fun a => s.win a x)) := by
  intro i
  refine ⟨_,s.limited i,?_⟩
  intro x y g a h
  have far : i ∉ s.watch a := fun m => h (mem_filter.mpr ⟨mem_univ _,m⟩)
  have eq := s.local_win a x y fun j hj => g j (fun e => far (e ▸ hj))
  simp [eq]

theorem wins_narrow : Narrow (degree n) (wins p c) := scheme_narrow (p.draw c).finite

theorem Narrow.map {A B I O : Type*} {d : ℕ} {s : (I → O) → Finset A}
    {t : (I → O) → Finset B} (h : Narrow d s) (f : A → B) (ok : A → Prop)
    (link : ∀ x b, b ∈ t x ↔ ∃ a ∈ s x, ok a ∧ f a = b) : Narrow d t := by
  intro i
  obtain ⟨u,small,agree⟩ := h i
  refine ⟨u.image f,card_image_le.trans small,?_⟩
  intro x y g b hb
  rw [link,link]
  refine exists_congr fun a => ?_
  by_cases ha : f a = b
  · have out : a ∉ u := fun m => hb (mem_image.mpr ⟨a,m,ha⟩)
    rw [agree x y g a out]
  simp [ha]

def influence (n : ℕ) := degree n * (n+1+degree n)

namespace Library
open MixRepair

variable {path : Bool} {M K : ℤ} {r : ℕ} (q : Library path M K r)
    (b : Rates (width r))

def toPort (a : q.pool.store.book.Atom) : Port :=
  Sum.elim q.ticket Subtype.val a.1

theorem whole_narrow : Narrow (degree (width r)) (q.whole b) := by
  refine (wins_narrow q.pool.store.book b).map q.toPort
    (fun a => ∃ j, a = q.pool.store.book.whole (.inl j)) ?_
  intro x z
  rw [q.mem_whole]
  constructor
  · rintro ⟨i,e,h⟩
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,⟨i,rfl⟩,e⟩
  rintro ⟨_,ha,⟨i,rfl⟩,e⟩
  exact ⟨i,e,(mem_filter.mp ha).2⟩

theorem active_narrow : Narrow (degree (width r)) (q.active b) := by
  refine (wins_narrow q.pool.store.book b).map q.toPort
    (fun a => ∃ j, a = q.pool.store.book.whole (.inr j)) ?_
  intro x z
  rw [q.mem_active]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,⟨⟨z,m⟩,rfl⟩,rfl⟩
  rintro ⟨_,ha,⟨i,rfl⟩,rfl⟩
  exact ⟨i.property,(mem_filter.mp ha).2⟩

theorem marked_narrow : Narrow (influence (width r)) (q.pool.store.marked b) := by
  intro i
  obtain ⟨u,small,h⟩ := (q.pool.store.book.limited b).cover i
  refine ⟨u,small,?_⟩
  intro x y g z hz
  rw [q.pool.store.mem_marked,q.pool.store.mem_marked]
  exact q.pool.store.book.local_mark b z x y fun j hj =>
    g j (fun e => hz (h z (e ▸ hj)))

#print axioms whole_narrow
#print axioms active_narrow
#print axioms marked_narrow

end Library
end
end Cut.MixMark
