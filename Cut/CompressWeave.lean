import Cut.CompressArms

/-!
List the interior vertices in insertion order. The order depends
only on the old chain and is fixed before the coordinates are chosen.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

def Weaves (k : ℕ) (xs ys : List V) :=
  ∀ {p q L u v}, Chain k p q L u v → ∀ g a Q, Reads g a Q ys L →
    (span (p.label a Q) (xs.map g) (q.label a Q)).Perm
      (L.map (Edge.length a Q) ++ [mag (u.label a Q - v.label a Q)])

theorem weave {k : ℕ} {xs : List V} (len : xs.length = 12*k) :
    ∃ ys : List V, ys.Perm xs ∧ Weaves k xs ys := by
  induction k generalizing xs with
  | zero =>
    have e : xs = [] := by simpa using len
    subst xs
    refine ⟨[],Perm.refl [],?_⟩
    intro p q L u v h g a Q _
    cases h
    exact Perm.refl _
  | succ k ih =>
    have slice : ∃ l m r : List V, xs = l ++ (m ++ r.reverse) ∧
        l.length = 6 ∧ m.length = 12*k ∧ r.length = 6 := by
      refine ⟨xs.take 6,(xs.drop 6).take (12*k),((xs.drop 6).drop (12*k)).reverse,?_,?_,?_,?_⟩
      · simp
      · simp [len]; omega
      · simp [len]; omega
      · simp [len]; omega

    obtain ⟨l,m,r,rfl,ll,lm,lr⟩ := slice
    obtain ⟨ys,pm,ok⟩ := ih lm
    refine ⟨l ++ (r ++ ys),?_,?_⟩
    · exact (perm_append_comm.trans (pm.append (reverse_perm r).symm)).append_left _
    intro p q L u v h g a Q read
    cases h with
    | cons hd rest =>
      rename_i s B
      rw [step_parts,append_assoc] at read
      obtain ⟨hl,hrm⟩ := read.split (by rw [arm_size,ll])
      obtain ⟨hr,hm⟩ := hrm.split (by rw [arm_size,lr])
      unfold Reads at hl hr
      rw [map_append,map_append,map_reverse,hl,hr]
      apply (span_step p q s a Q (m.map g)).trans
      rw [map_append,append_assoc]
      exact (ok rest g a Q hm).append_left _

#print axioms weave

end Cut.Compress
