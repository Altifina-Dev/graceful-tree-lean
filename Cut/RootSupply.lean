import Cut.RootTriples

/-!
While growing one short forest, keep the possible strings of forced
halves below all its other pending attachments free.
-/

namespace Cut.Root

open List

def Hold (h b : ℕ) (us : List ℕ) :=
  ∀ y ∈ us, ∀ i : ℕ, 1 ≤ i → i ≤ b → h ≠ 2^i*y

def Remote (z h b : ℕ) :=
  ∀ i j : ℕ, i ≤ b → j ≤ 64 → 2^i*z ≠ 2^j*h

def Keeps (us xs : List ℕ) (h b : ℕ) :=
  ∀ z ∈ us, ∀ c ≤ 64, Hold z c us → Remote z h b → Hold z c (xs ++ us)

variable {us xs ys : List ℕ} {h b x y z c : ℕ}

theorem apart_remote (h : Apart x y) (hb : b ≤ 64) : Remote x y b :=
  fun i j hi hj => h i j (hi.trans hb) hj

theorem Remote.half (r : Remote z h (b+1)) (e : 2*x = h) : Remote z x b := by
  intro i j hi hj eq
  apply r (i+1) j (by omega) hj
  rw [← e,pow_succ,Nat.mul_right_comm,eq,Nat.mul_right_comm,Nat.mul_assoc]

theorem Hold.mono (a : Hold h b us) (e : xs ⊆ us) : Hold h b xs :=
  fun y hy => a y (e hy)

theorem Hold.next (a : Hold h (b+1) us) (e : 2*x = h) (hx : 0 < x) :
    Hold x b (x :: us) := by
  intro y hy i lo hi eq
  rcases mem_cons.mp hy with rfl | hy
  · have := Nat.mul_le_mul_right y (show 2 ≤ 2^i from Nat.pow_le_pow_right (by decide : 0 < 2) lo)
    omega
  · apply a y hy (i+1) (by omega) (by omega)
    rw [← e,eq,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]

theorem Hold.add (a : Hold z c us) (hc : c ≤ 64) (e : Apart z x) :
    Hold z c (x :: us) := by
  intro y hy i lo hi
  rcases mem_cons.mp hy with rfl | hy
  · simpa using e 0 i (by decide) (hi.trans hc)
  · exact a y hy _ lo hi

theorem Hold.transfer (a : Hold z c us) (hc : c ≤ 64) (e : Fresh us xs)
    (hz : z ∈ us) : Hold z c (xs ++ us) := by
  intro y hy i lo hi
  rcases mem_append.mp hy with h | h
  · simpa using (e.clear y h z hz).symm 0 i (by decide) (hi.trans hc)
  · exact a y h _ lo hi

theorem Hold.fresh (hz : z ∈ xs) (hc : c ≤ 64) (hp : 0 < z) (e : Fresh us xs) :
    Hold z c (xs ++ us) := by
  intro y hy i lo hi eq
  by_cases hn : z = y
  · subst y
    have := Nat.mul_le_mul_right z (show 2 ≤ 2^i from Nat.pow_le_pow_right (by decide : 0 < 2) lo)
    omega
  have he : Apart z y := by
    rcases mem_append.mp hy with h | h
    · have hp : xs.Pairwise (fun i j => i ≠ j → Apart i j) := by
        apply e.inside.imp
        intro a b h _
        exact h
      have sym : Symmetric (fun i j => i ≠ j → Apart i j) := by
        intro i j r k
        exact (r k.symm).symm
      exact hp.forall_of_forall sym (fun _ _ b => (b rfl).elim) hz h hn
    · exact e.clear z hz y h
  exact he 0 i (by decide) (hi.trans hc) (by simpa using eq)

theorem Keeps.half (a : Keeps (x :: us) xs x b) (e : 2*x = h) :
    Keeps us (x :: xs) h (b+1) := by
  intro z hz c hc hz' r
  have hf : Hold z c (x :: us) := by
    intro y hy i lo hi
    rcases mem_cons.mp hy with rfl | hy
    · intro he
      apply r 1 i (by omega) (hi.trans hc)
      rw [← e,he,pow_one,Nat.mul_left_comm]
    · exact hz' _ hy _ lo hi
  apply (a _ (mem_cons_of_mem _ hz) c hc hf (r.half e)).mono
  intro y hy
  simp only [mem_append,mem_cons] at hy ⊢
  tauto

#print axioms Keeps.half

end Cut.Root
