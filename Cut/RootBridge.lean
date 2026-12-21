import Cut.RootForms

/-!
For any positive starting label different from the assigned debt,
seven new labels join it to the desired head by eight edges.
-/

namespace Cut.Root

open List

structure Connect (F p d H : ℕ) (xs : List ℕ) : Prop where
  size : xs.length = 7
  range : ∀ x ∈ xs, F < x ∧ x ≤ 10000*F ∧ modulus ∣ x
  pays : (lengths p (xs ++ [H])).Perm (d :: xs)

variable {F p d H v : ℕ} (a : Span F p d H) (b : Parameter F p H v)
include a b

theorem forward_ok (hp : p ≤ 5000*F) : Connect F p d H (forward p d H v) := by
  have := a.low
  have := a.high
  have := a.finish
  have := a.top
  have := b.high
  have := b.low
  have hd := a.ddiv
  have hs := a.sdiv
  have hh := a.hdiv
  have hr := b.residue
  let t := v+d
  let A := p+t
  let B := A+v
  let x := B+t
  have val : x % (2*modulus) = (p+v) % (2*modulus) := by
    unfold x B A t
    unfold modulus at *
    omega
  obtain ⟨hv,hx,hu,hw,eq,eq'⟩ := b.divisibility x hs hh val (by unfold x B A t; omega)
  change Connect F p d H [A,B,v,t,x,(H+x)/2,(H-x)/2]
  have et : t = v+d := rfl
  have ea : A = p+t := rfl
  have eb : B = A+v := rfl
  have ex : x = B+t := rfl
  refine ⟨rfl,?_,?_⟩
  · have ht : modulus ∣ t := Nat.dvd_add hv hd
    have ha : modulus ∣ A := Nat.dvd_add hs ht
    have hb : modulus ∣ B := Nat.dvd_add ha hv
    simp [hv,hx,hu,hw,ht,ha,hb]
    omega
  · have actual : lengths p ([A,B,v,t,x,(H+x)/2,(H-x)/2] ++ [H]) =
        [t,v,A,d,B,(H-x)/2,x,(H+x)/2] := by
      simp [lengths,gap]
      omega
    rw [actual,perm_iff_count]
    intro i
    simp only [count_cons]
    omega

theorem backward_ok (hp : 5000*F < p) : Connect F p d H (backward p d H v) := by
  have := a.low
  have := a.high
  have := a.finish
  have := a.top
  have := b.high
  have := b.low
  have hd := a.ddiv
  have hs := a.sdiv
  have hh := a.hdiv
  have hr := b.residue
  let t := v+d
  let A := p-t
  let B := A-v
  let x := B-t
  have val : x % (2*modulus) = (p+v) % (2*modulus) := by
    unfold x B A t
    unfold modulus at *
    omega
  obtain ⟨hv,hx,hu,hw,eq,eq'⟩ := b.divisibility x hs hh val (by unfold x B A t; omega)
  change Connect F p d H [t,v,A,B,x,(H+x)/2,(H-x)/2]
  have et : t = v+d := rfl
  have ea : A = p-t := rfl
  have eb : B = A-v := rfl
  have ex : x = B-t := rfl
  refine ⟨rfl,?_,?_⟩
  · have ht : modulus ∣ t := Nat.dvd_add hv hd
    have ha : modulus ∣ A := Nat.dvd_sub hs ht
    have hb : modulus ∣ B := Nat.dvd_sub ha hv
    simp [hv,hx,hu,hw,ht,ha,hb]
    omega
  · have actual : lengths p ([t,v,A,B,x,(H+x)/2,(H-x)/2] ++ [H]) =
        [A,d,B,v,t,(H-x)/2,x,(H+x)/2] := by
      simp [lengths,gap]
      omega
    rw [actual,perm_iff_count]
    intro i
    simp only [count_cons]
    omega

omit b in
theorem bridge (us : List ℕ) (space : ample F us) :
    ∃ xs, Connect F p d H xs ∧ Fresh us xs := by
  let r := (p+H) % (2*modulus)
  have hr : r < 2*modulus := Nat.mod_lt _ (by decide)
  have hc : 1000*F + 2*modulus*need us ≤ 1100*F := by unfold ample at space; omega
  have hh : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) a.finish
  by_cases hp : p ≤ 5000*F
  · obtain ⟨v,hv,hl,he,h⟩ := progression us (plus_good a.start a.pos hh a.debt) hr hc
    have param : Parameter F p H v := ⟨hv,hl,he⟩
    exact ⟨_,forward_ok a param hp,h _ (plus_eq a param hp)⟩
  · obtain ⟨v,hv,hl,he,h⟩ := progression us (minus_good a.pos hh a.debt) hr hc
    have param : Parameter F p H v := ⟨hv,hl,he⟩
    exact ⟨_,backward_ok a param (by omega),h _ (minus_eq a param (by omega))⟩

#print axioms bridge

end Cut.Root
