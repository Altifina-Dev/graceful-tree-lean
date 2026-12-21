import Cut.ManyCost
import Cut.ManyGrid

/-! Terminals are uncovered entries outside the central block and
any unused central entries. Each repair opens two reserve rows and
replaces them with a single balanced row in the output. -/

namespace Cut.Many
open Tiles List
noncomputable section

def Rich (r h b : ℕ) (L : List Row) :=
  ∀ (B : List Row), 2*B.length ≤ r →
  ∀ (i : Fin 3) (x : ℤ), h < level r x → level r x ≤ b+1 →
    ∃ (j k : Fin 3) (a d : Row), a ∈ L ∧ d ∈ L ∧ a ∉ B ∧ d ∉ B ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x+col j a+col k d = 0 ∧ Below r a x ∧ Below r d x

variable {b h r : ℕ} {u a d : Row} {T U : Columns} {x : ℤ} {i j k : Fin 3}

theorem distinct_spares (bal : a.Balanced) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (eq : x+col j a+col k d = 0) (sm : Below r a x) : a ≠ d := by
  rintro rfl
  have t := (Burn.permuted_sum ij ik jk a).symm.trans bal
  have e : col i a = x := by omega
  have := sm i
  rw [e] at this
  omega

theorem repair {L : List Row} (rich : Rich r h b L) (bal : ∀ a ∈ L, a.Balanced)
    (T : Columns) (B alive : List Row)
    (split : L.Perm (B ++ alive)) (room : 2*B.length + 4*cost r h T ≤ r)
    (cap : ∀ c, ∀ x ∈ T c, level r x ≤ b+1) :
    ∃ (U : Columns) (J : List Row), (∀ u ∈ J, u.Balanced) ∧ J.length ≤ alive.length ∧
      (∀ c, (T c ++ alive.map (col c)).Perm (U c ++ J.map (col c))) ∧
      ∀ c, ∀ x ∈ U c, x ∈ band (radius r h) := by
  induction T using WellFounded.induction (measure (cost r h)).wf generalizing B alive with
  | h T ih =>
    by_cases central : ∀ c, ∀ x ∈ T c, x ∈ band (radius r h)
    · exact ⟨T,alive,fun _ hu => bal _ (split.symm.subset (mem_append_right _ hu)),
        le_rfl,fun _ => Perm.refl _,central⟩
    push Not at central
    obtain ⟨i,x,hx,big⟩ := central
    have large : h < level r x := lt_of_not_ge (mt level_le.mp big)
    have hi := cap i x hx
    obtain ⟨j,k,a,d,ha,hd,fa,fd,ij,ik,jk,eq,sa,sd⟩ := rich B (by omega) i x large hi
    have aa := (mem_append.mp (split.subset ha)).resolve_left fa
    have dd := (mem_append.mp (split.subset hd)).resolve_left fd
    have ne := distinct_spares (bal _ ha) ij ik jk eq sa
    obtain ⟨rest,p⟩ := split_packets (Q := [a,d]) (L := alive)
      (by simpa using And.intro aa dd) (by simp [ne])
    obtain ⟨u,U,ub,ux,ch⟩ := Burn.change hx ij ik jk eq
    have dec := decreases large sa sd ch ux
    have next (c) (y) (hy : y ∈ U c) : level r y ≤ b+1 := by
      have m := (ch c).symm.subset (mem_append_left _ hy)
      rcases mem_append.mp m with ht | hv
      · exact cap c y ht
      rcases mem_cons.mp hv with rfl | hv
      · exact (sa c).le.trans hi
      rw [mem_singleton.mp hv]
      exact (sd c).le.trans hi
    have part : L.Perm ((B++[a,d]) ++ rest) := by
      rw [append_assoc]
      exact split.trans (p.append_left _)
    obtain ⟨V,J,ok,len,cover,final⟩ := ih U dec (B++[a,d]) rest part
      (by simp only [length_append,length_cons,length_nil]; omega) next
    refine ⟨V,u::J,forall_mem_cons.mpr ⟨ub,ok⟩,?_,?_,final⟩
    · have h := p.length_eq
      simp only [length_append,length_cons,length_nil] at h ⊢
      omega
    intro c
    have g := ch.replace (show alive.Perm (a :: d :: rest) from p) [] c
    simp only [append_nil,map_append,map_cons,map_nil] at g
    rw [map_cons]
    refine g.trans ?_
    rw [← append_assoc]
    exact ((cover c).append_right [col c u]).trans (by
      rw [append_assoc]; exact perm_append_comm.append_left _)

#print axioms repair

end
end Cut.Many
