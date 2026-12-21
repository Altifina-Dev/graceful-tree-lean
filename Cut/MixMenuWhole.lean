import Cut.MixMenuJointMarks
import Cut.MixMenuSmall
import Cut.MixMenuMean

/-!
Activating entire batches costs only the larger probability. The
events used to repair an ordinary entry may therefore be budgeted
before choosing the rate of individual offers.
-/

namespace Cut.MixMenu.Book
open Finset Pick
open scoped Classical
noncomputable section

variable {X Y R : Type*} {n : ℕ} [DecidableEq R] (p : Book X Y R n)

def needAll (x : X) := (p.goods x).biUnion p.claim

variable [Fintype X] (c : Rates n)

def taken (i : X) := p.win c (p.whole i)

theorem batch {k : ℕ} (u : Finset X) (s : u.card ≤ k)
    (compatible : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (p.needAll i) (p.needAll j)) :
    c.θ^k ≤ prob (menus (p.laws c)) (fun x => ∀ i ∈ u, p.taken c i x) := by
  refine p.force c (u.image p.whole) (card_image_le.trans s) ?_
    _ (c.pos.le.trans c.order) c.le_one ?_ _ ?_
  · intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact compatible i hi j hj (fun e => ne (congrArg _ e))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact le_rfl
  exact fun _ h i hi => h _ (mem_image_of_mem _ hi)

theorem taken_mark {i : X} {y : Y} {x : p.State c}
    (h : p.taken c i x) (g : y ∈ p.goods i) : p.marked c y x :=
  ⟨p.whole i,g,h⟩

theorem distinct {i j : X} {x : p.State c}
    (u : p.taken c i x) (v : p.taken c j x) (ne : i ≠ j) :
    Disjoint (p.needAll i) (p.needAll j) :=
  p.no_overlap _ u v fun h => ne (congrArg Sigma.fst h)

def extra (i : X) (y : ↥(p.goods i)) := p.win c (p.one i y)

theorem extra_chance (i : X) (y : ↥(p.goods i)) :
    prob (menus (p.laws c)) (p.extra c i y) = c.ψ :=
  rekey ((p.draw c).finite.chance (p.one i y))

theorem mark_iff (y : Y) (x : p.State c) :
    p.marked c y x ↔ ∃ i : X, ∃ hy : y ∈ p.goods i,
      p.taken c i x ∨ p.extra c i ⟨y,hy⟩ x := by
  constructor
  · rintro ⟨⟨i,_|z⟩,m,h⟩
    · exact ⟨i,m,.inl h⟩
    have e : y = z.val := mem_singleton.mp m
    subst y
    exact ⟨i,z.property,.inr h⟩
  rintro ⟨i,hy,h|h⟩
  · exact p.taken_mark c h hy
  exact ⟨p.one i ⟨y,hy⟩,mem_singleton_self _,h⟩

#print axioms batch
#print axioms mark_iff

end
end Cut.MixMenu.Book
