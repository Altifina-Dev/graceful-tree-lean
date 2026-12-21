import Cut.BurnLoop

/-!
Contraction to the central interval of radius m/500. At most
factor times the initial defect many rows of the starting matching
are unavailable at the end. The same bound holds for each of the
three remaining terminal lists.
-/

namespace Cut.Burn

open Fibers Tiles List

theorem balanced_sum {L : List Row} (bal : ∀ a ∈ L, a.Balanced) :
    (L.map (col 0)).sum + (L.map (col 1)).sum + (L.map (col 2)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨hb,tail⟩ := forall_mem_cons.mp bal
    have := ih tail
    change col 0 a + col 1 a + col 2 a = 0 at hb
    simp only [map_cons,sum_cons]
    omega

theorem start {m : ℤ} {d : ℕ} {L blocked alive : List Row} {D term : Columns}
    (alive_eq : L.Perm (blocked ++ alive)) (number : blocked.length ≤ d)
    (split : ∀ c, (D c).Perm (term c ++ alive.map (col c)))
    (ts : ∀ c, 2 ≤ (term c).length ∧ (term c).length ≤ d) :
    State m (factor*d) L D term [] alive blocked := by
  have b := cost_bound (T := term) (d := d) m (fun c => (ts c).2)
  have e : factor*d = d+6*(limit*d) := by rw [factor,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  refine ⟨alive_eq,by simp,by simpa using split,by omega,?_⟩
  intro c
  have := ts c
  omega

theorem contract {m : ℤ} {d : ℕ} {L blocked alive : List Row} {D term : Columns}
    (_hm : 0 < m) (sp : Spares m L) (bal : ∀ a ∈ L, a.Balanced)
    (alive_eq : L.Perm (blocked ++ alive)) (number : blocked.length ≤ d)
    (split : ∀ c, (D c).Perm (term c ++ alive.map (col c)))
    (ts : ∀ c, 2 ≤ (term c).length ∧ (term c).length ≤ d)
    (distinct : ∀ c, (D c).Nodup) (bound : ∀ c, ∀ x ∈ D c, |x| ≤ m)
    (equal : ∀ c, (D c).length = (D 0).length)
    (total : (D 0).sum + (D 1).sum + (D 2).sum = 0)
    (room : 2*((factor*d : ℕ):ℤ) ≤ budget m) :
    ∃ (small : Columns) (done intact burned : List Row) (s : ℕ),
      L.Perm (burned ++ intact) ∧ burned.length ≤ factor*d ∧
      (∀ a ∈ done ++ intact, a.Balanced) ∧
      (∀ c, (D c).Perm (small c ++ (done++intact).map (col c))) ∧
      2 ≤ s ∧ s ≤ factor*d ∧ (∀ c, (small c).length = s) ∧
      (∀ c, (small c).Nodup) ∧ (∀ c, ∀ x ∈ small c, |x| ≤ m/500) ∧
      (small 0).sum + (small 1).sum + (small 2).sum = 0 := by
  obtain ⟨small,done,intact,burned,h,central⟩ :=
    (start alive_eq number split ts).finish sp room bound
  have balanced : ∀ a ∈ done ++ intact, a.Balanced := by
    intro a ha
    rcases mem_append.mp ha with hd | hi
    · exact h.balanced a hd
    · exact bal a (h.rows.symm.subset (mem_append_right _ hi))
  have p (c) : (D c).Perm (small c ++ (done++intact).map (col c)) :=
    (h.target c).trans ((perm_append_comm.map _).append_left _)
  have sz := h.size 0
  have b := h.opened
  refine ⟨small,done,intact,burned,(small 0).length,h.rows,by omega,
    balanced,p,sz.1,by omega,?_,?_,central,?_⟩
  · intro c
    have e₁ := (p c).length_eq
    have e₂ := (p 0).length_eq
    rw [length_append,length_map] at e₁ e₂
    have := equal c
    omega
  · exact fun c => (nodup_append.mp ((p c).nodup (distinct c))).1
  · have eq (c) := (p c).sum_eq
    simp only [sum_append] at eq
    rw [eq,eq,eq] at total
    have := balanced_sum balanced
    omega

#print axioms start
#print axioms contract

end Cut.Burn
