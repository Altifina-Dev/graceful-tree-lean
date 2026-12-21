import Cut.CompressTracks

/-!
Between two consecutive distinguished vertices retain the two
outer interior vertices, if present, and at most eleven others.
The retained parent of a protected vertex is its old parent.
-/

namespace Cut.Compress

open G57 List

variable {V : Type*}

def Closed (ls : List (Link V)) :=
  ∀ l ∈ ls, l.top ∈ ls.map Link.bot

theorem plain_routes (p : V → V) (xs : List V) :
    (xs.map (Link.plain p)).flatMap Link.route = xs := by
  induction xs <;> simp_all [Link.plain_route]

theorem plain_bottoms (p : V → V) (xs : List V) :
    (xs.map (Link.plain p)).map Link.bot = xs := by
  induction xs <;> simp_all [Link.plain_bot]

theorem plain_safe_all (p : V → V) (B : Finset V) (xs : List V) :
    ∀ l ∈ xs.map (Link.plain p), l.Safe p B := by
  intro l hl
  obtain ⟨x,_,rfl⟩ := mem_map.mp hl
  exact Link.plain_safe ..

theorem plain_upper {p : V → V} {v : V} {xs : List V} (a : Up p v xs) :
    ∀ l ∈ xs.map (Link.plain p), l.top ∈ v :: xs := by
  intro l hl
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hl
  exact a.parent hx

structure Segment (p : V → V) (B : Finset V) (v w : V) (xs : List V)
    (ls : List (Link V)) : Prop where
  cover : ls.flatMap Link.route = w::xs
  first : w ∈ ls.map Link.bot
  parent : ∀ l ∈ ls, l.top ∈ v :: ls.map Link.bot
  limit : ls.length ≤ 14
  safe : ∀ l ∈ ls, l.Safe p B

theorem shorten {p : V → V} {B : Finset V} {v w : V} {xs : List V}
    (a : Up p v (w::xs)) (clear : ∀ x ∈ xs, x ∉ B) :
    ∃ ls, Segment p B v w xs ls := by
  by_cases hs : xs.length ≤ 13
  · refine ⟨(w::xs).map (Link.plain p),plain_routes ..,?_,?_,?_,plain_safe_all _ _ _⟩
    · rw [plain_bottoms]; exact mem_cons_self
    · rw [plain_bottoms]; exact plain_upper a
    · rw [length_map,length_cons]; omega
  rcases xs with _ | ⟨x,ys⟩
  · simp at hs
  rw [length_cons] at hs
  let m := 12*((ys.length-1)/12)
  have size : m < ys.length ∧ ys.length ≤ m+12 := by unfold m; omega
  obtain ⟨via,z,zs,hd,le⟩ : ∃ via z zs, ys = via ++ z::zs ∧ via.length = m := by
    have split := take_append_drop m ys
    have short := length_drop (i := m) (l := ys)
    have len : (ys.take m).length = m := by simp [Nat.min_eq_left size.1.le]
    cases he : ys.drop m with
    | nil => rw [he,length_nil] at short; omega
    | cons z zs =>
      rw [he] at split
      exact ⟨_,_,_,split.symm,len⟩
  have len := congrArg List.length hd
  rw [length_append,le,length_cons] at len
  rw [hd] at a clear ⊢
  let l : Link V := ⟨x,z,via⟩
  have pair : Up p z l.route ∧ Up p v (z::zs) := Up.split.mp
    (show Up p v ((x::via) ++ z::zs) from a.2)

  have next : p w = x := a.1
  refine ⟨Link.plain p w :: l :: (z::zs).map (Link.plain p),?_,?_,?_,?_,?_⟩
  · rw [flatMap_cons,flatMap_cons,plain_routes,Link.plain_route]
    rfl
  · exact mem_cons_self
  · rw [map_cons (f := Link.bot),map_cons (f := Link.bot),plain_bottoms]
    intro t ht
    rcases mem_cons.mp ht with rfl | ht
    · simp [Link.plain_top,next,l]
    rcases mem_cons.mp ht with rfl | ht
    · simp [l]
    have := plain_upper pair.2 t ht
    simp only [mem_cons] at this ⊢
    tauto
  · rw [length_cons,length_cons,length_map,length_cons]
    omega
  · rw [forall_mem_cons,forall_mem_cons]
    exact ⟨Link.plain_safe ..,⟨pair.1,⟨_,le⟩,fun _ =>
      ⟨clear z (by simp),clear x mem_cons_self⟩⟩,plain_safe_all _ _ _⟩

#print axioms shorten

end Cut.Compress
