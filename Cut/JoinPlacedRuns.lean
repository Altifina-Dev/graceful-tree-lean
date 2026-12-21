import Cut.JoinAnchorWidth

/-!
The common bands have three sorts of runs. A remainder connects the
two ends of a short chain. An incidence runs towards a mark. In the
inner opening each end of an exceptional edge also runs to a mark.
-/

namespace Cut.Join.Grid

open Finset G57

abbrev Task (m : ℕ) := Fin 3 × Leg m

def remainder {m : ℕ} (i : Fin m) : Task m := (0,i,false)
def incidence {m : ℕ} (z : Leg m) : Task m := (1,z)
def extra {m : ℕ} (z : Leg m) : Task m := (2,z)

def extendCount (h depth : ℕ) (c s : Bool) :=
  if (depth+h+1)%2 = (c.toNat+s.toNat)%2 then h else h+1

theorem extend_spec (h depth : ℕ) (c s : Bool) :
    (extendCount h depth c s = h ∨ extendCount h depth c s = h+1) ∧
    (depth+extendCount h depth c s+1)%2 = (c.toNat+s.toNat)%2 := by
  unfold extendCount
  split <;> omega

namespace Initial

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

def boundary (s : Bool) := if s then b₀ I.d I.l + 6*I.k else I.top

noncomputable def previous (W Q : ℕ) (u v : Ranks (Leg m)) (s b : Bool) :=
  if s then I.reserved true b ++
    (if b then [] else I.es.flatMap (tips (b₀ I.d I.l)))
  else I.afterAnchor W Q u v b

def port (s : Bool) (z : Leg m) := if z.1 = I.cut then I.rootAt s else I.startNode z
def startRank (v : Ranks (Leg m)) (s : Bool) (z : Leg m) :=
  if s then I.rank true (I.port s z) else v (z,1)

noncomputable def depth (W : ℕ) (s : Bool) (i : Fin m) :=
  if s then 0 else if i = I.cut then 1 else I.steps W i+1

def ex (i : Fin m) : Exception := (I.es[i.val]?).getD (0,0)
def exColor (i : Fin m) : Bool := decide (i.val < I.d/2)

def exRank (z : Leg m) := b₀ I.d I.l + (I.ex z.1).1 + (if z.2 then (I.ex z.1).2 else 0)

def nextSet (Q : ℕ) (s : Bool) : Finset (Task m) :=
  univ.filter (fun y =>
    if y.1 = 0 then y.2.2 = false ∧ L.len y.2.1 < K*h ∧ I.side (I.kid y.2.1) = s ∧
      (if s then 2 ≤ L.len y.2.1 else Q < L.len y.2.1)
    else if y.1 = 1 then K*h ≤ L.len y.2.1 ∧ (if y.2.1 = I.cut then y.2.2 = false else s = false)
    else s = true ∧ y.2.1.val < I.d)

noncomputable def nextPath (W : ℕ) (v : Ranks (Leg m)) (s : Bool) (y : Task m) : Run :=
  let z := y.2
  if y.1 = 0 then
    ⟨L.len z.1 - 2*I.depth W s z.1 - 1,
      I.startRank v s (z.1,false),I.startRank v s (z.1,true),true⟩
  else if y.1 = 1 then
    ⟨extendCount h (I.depth W s z.1) (I.color (I.port s z)) s,I.startRank v s z,0,false⟩
  else
    ⟨extendCount h 0 (I.exColor z.1) true,I.exRank z,0,false⟩

theorem mem_remainder {s : Bool} {i : Fin m} : remainder i ∈ I.nextSet Q s ↔
    L.len i < K*h ∧ I.side (I.kid i) = s ∧ (if s then 2 ≤ L.len i else Q < L.len i) := by
  simp [nextSet,remainder]

theorem mem_incidence {s : Bool} {z : Leg m} : incidence z ∈ I.nextSet Q s ↔
    K*h ≤ L.len z.1 ∧ (if z.1 = I.cut then z.2 = false else s = false) := by
  simp [nextSet,incidence]

theorem mem_extra {s : Bool} {z : Leg m} : extra z ∈ I.nextSet Q s ↔ s = true ∧ z.1.val < I.d := by
  simp [nextSet,extra]

theorem classify {s : Bool} {y : Task m} (hy : y ∈ I.nextSet Q s) :
    (∃ i, y = remainder i) ∨ (∃ z, y = incidence z) ∨ (∃ z, y = extra z) := by
  rcases y with ⟨j,i,b⟩
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl
  · have hb : b = false := by simp [nextSet] at hy; exact hy.1
    exact Or.inl ⟨i,by rw [hb]; rfl⟩
  · exact Or.inr (Or.inl ⟨(i,b),rfl⟩)
  · exact Or.inr (Or.inr ⟨(i,b),rfl⟩)

theorem task_count (s : Bool) (Q : ℕ) : (I.nextSet Q s).card ≤ 10*m := by
  have := card_le_univ (I.nextSet Q s)
  simp [Task,Leg] at this
  omega

theorem exception_count : I.es.length = I.d := by
  obtain ⟨_,h⟩ := I.inner.exceptions
  exact h.count

theorem ex_mem {i : Fin m} (hi : i.val < I.d) : I.ex i ∈ I.es := by
  have h : i.val < I.es.length := by rwa [I.exception_count]
  rw [ex,List.getElem?_eq_getElem h]
  exact List.getElem_mem _

theorem ex_band {z : Leg m} (hz : z.1.val < I.d) :
    I.exRank z ∈ tips (b₀ I.d I.l) (I.ex z.1) ∧ I.exRank z < I.boundary true := by
  obtain ⟨_,h⟩ := I.inner.exceptions
  have e := (h.bounds _ (I.ex_mem hz)).2
  have := I.wide
  unfold exRank tips boundary
  cases z.2 <;> simp <;> omega

theorem ex_start {z : Leg m} (hz : z.1.val < I.d) (u v : Ranks (Leg m)) :
    I.exRank z ∈ I.previous W Q u v true false :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,I.ex_mem hz,(I.ex_band hz).1⟩)

theorem inner_start {x : Principal m} (hx : I.side x = true) (u v : Ranks (Leg m)) :
    I.rank true x ∈ I.previous W Q u v true false ∧ I.rank true x < I.boundary true := by
  refine ⟨List.mem_append_left _ (I.reserved_mem hx),?_⟩
  have := I.wide
  have lo : I.rank true x < b₀ I.d I.l+4*I.k := (I.inner.range x).2
  simp only [boundary,if_true]
  omega

variable (a : Parameters p K J B E h g W Q)
include a

theorem previous_length (u v : Ranks (Leg m)) (s b : Bool) :
    (I.previous W Q u v s b).length ≤ 10*(Q+2)*m := by
  cases s
  · exact I.anchor_length a u v b
  · have aux : (I.es.flatMap (tips (b₀ I.d I.l))).length = 2*I.d := by
      obtain ⟨_,h⟩ := I.inner.exceptions
      have := h.number
      rw [List.length_append] at this
      omega
    have hh := I.reserved_length true b
    have h₁ := I.inner.copies.small
    have h₂ := a.size
    rw [Nat.mul_assoc 10,Nat.add_mul]
    simp only [previous,if_true,List.length_append]
    split <;> simp only [List.length_nil,aux] <;> omega

theorem depth_max (s : Bool) (i : Fin m) : 2*I.depth W s i+10 < Q := by
  have := a.enough
  have := I.steps_le W i
  unfold depth
  split_ifs <;> omega

#print axioms previous_length
#print axioms depth_max

end Initial

end Cut.Join.Grid
