import Cut.JoinMarks

/-!
A finite placement lemma for windows and bands. In the list attached
to a new vertex, none represents the vertex itself and some y the
sum with a previously placed neighbor y. Only entries of the same
kind must be separated.
-/

namespace Cut.Join.Grid

open Finset

structure Sites (α : Type*) where
  work : Finset α
  stage : α → ℕ
  prev : α → List α
  base : α → ℕ
  used : Bool → List ℕ
  lo : α → ℕ
  hi : α → ℕ
  g : ℕ

namespace Sites

variable {α : Type*} {p : Sites α} {S : Finset α} {x : α} {r : α → ℕ}

def slots (p : Sites α) (x : α) : List (Option α) := none :: (p.prev x).map some

def value (r : α → ℕ) (x : α) (u : Option α) := r x + u.elim 0 r

def inside (p : Sites α) (x : α) (a : ℕ) := p.lo x ≤ a ∧ a < p.hi x

structure Schedule (p : Sites α) : Prop where
  small : ∀ x ∈ p.work, (p.prev x).length ≤ 2
  earlier : ∀ x ∈ p.work, ∀ y ∈ p.prev x, y ∈ p.work → p.stage y < p.stage x
  old : ∀ x ∈ p.work, ∀ y ∈ p.prev x, y ∉ p.work → p.base y ∈ p.used false
  mates : ∀ x ∈ p.work, ∀ y ∈ p.prev x, ∀ z ∈ p.prev x,
    y ∉ p.work → z ∉ p.work → y ≠ z → separated p.g (p.base y) (p.base z)

structure Valid (p : Sites α) (S : Finset α) (r : α → ℕ) : Prop where
  fixed : ∀ x ∉ p.work, r x = p.base x
  window : ∀ x ∈ S, p.inside x (r x)
  clean : ∀ x ∈ S, ∀ u ∈ p.slots x, ∀ z ∈ p.used u.isSome,
    separated p.g (value r x u) z
  distinct : ∀ x ∈ S, ∀ u ∈ p.slots x, ∀ y ∈ S, ∀ v ∈ p.slots y,
    u.isSome = v.isSome → (x ≠ y ∨ u ≠ v) → separated p.g (value r x u) (value r y v)

/-- It suffices to count a local list of occupied ranks and sums. -/
structure Budget (p : Sites α) (S : Finset α) (r : α → ℕ) (x : α) (bad : List ℕ) : Prop where
  room : p.lo x + 2*p.g*(3*bad.length) < p.hi x
  old : ∀ a, p.inside x a → ∀ u ∈ p.slots x, ∀ z ∈ p.used u.isSome,
    z ∈ bad ∨ separated p.g (a + u.elim 0 r) z
  done : ∀ a, p.inside x a → ∀ u ∈ p.slots x, ∀ y ∈ S, ∀ v ∈ p.slots y,
    u.isSome = v.isSome → value r y v ∈ bad ∨ separated p.g (a + u.elim 0 r) (value r y v)

def Supplied (p : Sites α) := ∀ x ∈ p.work, ∀ S ⊆ p.work, x ∉ S →
  (∀ y ∈ S, p.stage y ≤ p.stage x) → (∀ y ∈ p.prev x, y ∈ p.work → y ∈ S) →
  (∀ y ∈ S, ∀ z ∈ p.prev y, z ∈ p.work → z ∈ S) →
  ∀ r, p.Valid S r → ∃ bad, p.Budget S r x bad

theorem mem_some {y : α} : some y ∈ p.slots x ↔ y ∈ p.prev x := by simp [slots]
theorem mem_none : none ∈ p.slots x := List.mem_cons_self ..

theorem Valid.neighbors (h : Valid p S r) (s : Schedule p) (hx : x ∈ p.work)
    (prev : ∀ y ∈ p.prev x, y ∈ p.work → y ∈ S)
    {y z : α} (hy : y ∈ p.prev x) (hz : z ∈ p.prev x) (ne : y ≠ z) :
    separated p.g (r y) (r z) := by
  by_cases a : y ∈ p.work <;> by_cases b : z ∈ p.work
  · exact h.distinct y (prev y hy a) none mem_none z (prev z hz b) none mem_none rfl (Or.inl ne)
  · rw [h.fixed z b]
    exact h.clean y (prev y hy a) none mem_none _ (s.old _ hx _ hz b)
  · rw [h.fixed y a]
    exact (h.clean z (prev z hz b) none mem_none _ (s.old _ hx _ hy a)).symm
  · rw [h.fixed y a,h.fixed z b]
    exact s.mates _ hx y hy z hz a b ne

theorem Budget.choose {bad : List ℕ} (h : Budget p S r x bad) (s : Schedule p)
    (hx : x ∈ p.work) :
    ∃ a, p.inside x a ∧ ∀ u ∈ p.slots x, ∀ z ∈ bad, separated p.g (a + u.elim 0 r) z := by
  let f := fun (u : Option α) (i : ℕ) => p.lo x + 2*p.g*i + u.elim 0 r
  let A := range (3*bad.length+1)
  have size : (p.slots x).length ≤ 3 := by
    rw [slots,List.length_cons,List.length_map]
    have := s.small _ hx
    omega
  have room : ((p.slots x).map f).length*bad.length < A.card := by
    rw [List.length_map,card_range]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ size)
  have sep : ∀ w ∈ (p.slots x).map f, Apart p.g A w := by
    intro w hw i _ j _ ne
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    have := multiples (unit := 2*p.g) ne
    unfold f separated at *
    omega
  obtain ⟨i,hi,good⟩ := avoid_all sep room
  have := Nat.mul_le_mul_left (2*p.g) (Nat.le_of_lt_succ (mem_range.mp hi))
  have := h.room
  exact ⟨_,⟨Nat.le_add_right (p.lo x) (2*p.g*i),by omega⟩,
    fun u hu => good _ (List.mem_map_of_mem hu)⟩

#print axioms Valid.neighbors
#print axioms Budget.choose

theorem place_one [DecidableEq α] (s : Schedule p) (h : Valid p S r) (sub : S ⊆ p.work) (hx : x ∈ p.work)
    (fresh : x ∉ S) (earlier : ∀ y ∈ S, p.stage y ≤ p.stage x)
    (prev : ∀ y ∈ p.prev x, y ∈ p.work → y ∈ S)
    (closed : ∀ y ∈ S, ∀ z ∈ p.prev y, z ∈ p.work → z ∈ S)
    (sup : Supplied p) : ∃ t, Valid p (insert x S) t := by
  classical
  obtain ⟨bad,b⟩ := sup x hx S sub fresh earlier prev closed r h
  obtain ⟨a,ha,good⟩ := b.choose s hx
  let t := Function.update r x a
  have tx : t x = a := Function.update_self ..
  have ty (y) (hy : y ∈ S) : t y = r y :=
    Function.update_of_ne (show y ≠ x from fun he => fresh (he ▸ hy)) _ _
  have ok (y) (hy : y ∈ insert x S) (u) (hu : u ∈ p.slots y) :
      value t y u = t y + u.elim 0 r := by
    cases u with
    | none => rfl
    | some z =>
      have mem : y ∈ p.work := (insert_subset hx sub) hy
      have l : p.stage x < p.stage y → False := by
        have le : p.stage y ≤ p.stage x :=
          (mem_insert.mp hy).elim (fun e => e ▸ le_rfl) (earlier y)
        exact Nat.not_lt_of_ge le
      have ne : z ≠ x := by
        intro he
        subst z
        exact l (s.earlier y mem x (mem_some.mp hu) hx)
      exact congrArg (t y + ·) (Function.update_of_ne ne _ _)
  have old (y) (hy : y ∈ S) (u) (hu : u ∈ p.slots y) : value t y u = value r y u := by
    rw [ok y (mem_insert_of_mem hy) u hu,ty y hy]
    rfl
  have new (u) (hu : u ∈ p.slots x) : value t x u = a + u.elim 0 r := by
    rw [ok x (mem_insert_self ..) u hu,tx]
  have sep (u) (hu : u ∈ p.slots x) (y) (hy : y ∈ S) (v) (hv : v ∈ p.slots y)
      (e : u.isSome = v.isSome) : separated p.g (value t x u) (value t y v) := by
    rw [new _ hu,old _ hy _ hv]
    exact (b.done a ha u hu y hy v hv e).elim (good u hu _) id
  refine ⟨t,?_,?_,?_,?_⟩
  · intro y hy
    exact (Function.update_of_ne (show y ≠ x from fun e => hy (e ▸ hx)) a r).trans (h.fixed y hy)
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · rwa [tx]
    · rw [ty y hy]
      exact h.window y hy
  · intro y hy u hu z hz
    rcases mem_insert.mp hy with rfl | hy
    · rw [new u hu]
      exact (b.old a ha u hu z hz).elim (good u hu z) id
    · rw [old y hy u hu]
      exact h.clean y hy u hu z hz
  · intro y hy u hu z hz v hv e ne
    rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
    · rw [new _ hu,new _ hv]
      have hn := ne.resolve_left (by simp)
      cases u <;> cases v <;> simp only [Option.isSome_none,Option.isSome_some,
        Option.some.injEq,ne_eq,not_true_eq_false,Bool.true_eq_false,Bool.false_eq_true] at e hn
      have := h.neighbors s hx prev (mem_some.mp hu) (mem_some.mp hv) hn
      simp only [Option.elim_some,separated] at *
      omega
    · exact sep _ hu _ hz' _ hv e
    · exact (sep _ hv _ hy' _ hu e.symm).symm
    · rw [old y hy' _ hu,old z hz' _ hv]
      exact h.distinct y hy' _ hu z hz' _ hv e ne

theorem place (s : Schedule p) (sup : Supplied p) : ∃ r, Valid p p.work r := by
  classical
  have aux (A : Finset α) (sub : A ⊆ p.work)
      (closed : ∀ x ∈ A, ∀ y ∈ p.work, p.stage y < p.stage x → y ∈ A) :
      ∃ r, Valid p A r := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hn : A.Nonempty
      · obtain ⟨x,hx,maximal⟩ := exists_max_image A p.stage hn
        have prior (w) (hw : w ∈ A) (y) (hy : y ∈ p.work)
            (lt : p.stage y < p.stage w) : y ∈ A.erase x := by
          refine mem_erase.mpr ⟨?_,closed w hw y hy lt⟩
          intro e
          subst y
          exact (maximal w hw).not_gt lt
        have sub' := Subset.trans (erase_subset x A) sub
        obtain ⟨r,h⟩ := ih _ (erase_ssubset hx) sub'
          (fun w hw => prior w (mem_erase.mp hw).2)
        have h₁ := place_one s h sub' (sub hx) (notMem_erase x A)
          (fun y hy => maximal y (mem_erase.mp hy).2)
          (fun y hy hm => prior x hx y hm (s.earlier _ (sub hx) y hy hm))
          (fun y hy z hz hm => prior y (mem_erase.mp hy).2 z hm
            (s.earlier y (sub' hy) z hz hm)) sup
        rwa [insert_erase hx] at h₁
      · rw [not_nonempty_iff_eq_empty.mp hn]
        exact ⟨p.base,fun _ _ => rfl,by simp,by simp,by simp⟩
  exact aux _ Subset.rfl (fun _ _ _ hy _ => hy)

#print axioms place_one
#print axioms place

end Sites

end Cut.Join.Grid
