import Cut.Routing
import Cut.TilesBatch
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Translate between the three centered lists and a matching of
balanced rows. Only the first column needs to be duplicate free in
order to read the matching as a function. -/

namespace Cut.Tiles
open List

abbrev Columns := Fin 3 → List ℤ

def columns (a b c : List ℤ) : Columns :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | _ => c

structure Targets (r cap : ℕ) (D : Columns) : Prop where
  centered : ∀ i, Exchange.Centered r (D i)
  length : ∀ i, (D i).length = (D 0).length
  enough : 2*r+1 ≤ (D 0).length + cap
  total : (D 0).sum + (D 1).sum + (D 2).sum = 0

variable {r cap : ℕ} {a b c : List ℤ} {D E : Columns} {T : List Row}

theorem targets (ha : Exchange.Centered r a) (hb : Exchange.Centered r b)
    (hc : Exchange.Centered r c) (hab : a.length = b.length) (hac : a.length = c.length)
    (size : 2*r+1 ≤ a.length + cap) (bal : a.sum + b.sum + c.sum = 0) :
    Targets r cap (columns a b c) := by
  refine ⟨?_,?_,size,bal⟩
  · intro i
    rcases col_cases i with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · intro i
    rcases col_cases i with rfl | rfl | rfl
    · rfl
    · exact hab.symm
    · exact hac.symm

theorem centered_length (ha : Exchange.Centered r a) : a.length ≤ 2*r+1 := by
  have sub : a.toFinset ⊆ Finset.Icc (-(r : ℤ)) r := by
    intro x hx
    exact Finset.mem_Icc.mpr (ha.2 _ (mem_toFinset.mp hx))
  have e := Finset.card_le_card sub
  rw [toFinset_card_of_nodup ha.1,Int.card_Icc] at e
  omega

theorem rows_sum (bal : ∀ t ∈ T, t.Balanced) :
    (T.map (col 0)).sum + (T.map (col 1)).sum + (T.map (col 2)).sum = 0 := by
  induction T with
  | nil => simp
  | cons a T ih =>
    have ha : col 0 a + col 1 a + col 2 a = 0 := bal a (mem_cons_self ..)
    have ht := ih (fun t h => bal t (mem_cons_of_mem _ h))
    simp only [map_cons,sum_cons]
    omega

theorem Targets.residual (input : Targets r cap D) (bal : ∀ t ∈ T, t.Balanced)
    (cover : ∀ i, (D i).Perm (E i ++ T.map (col i))) :
    (∀ i, Exchange.Centered r (E i)) ∧ (∀ i, (E i).length = (E 0).length) ∧
      (E 0).sum + (E 1).sum + (E 2).sum = 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have hc := input.centered i
    exact ⟨(nodup_append.mp ((cover i).nodup hc.1)).1,fun x hx =>
      hc.2 _ ((cover i).mem_iff.mpr (mem_append_left _ hx))⟩
  · intro i
    have e := input.length i
    rw [(cover i).length_eq,(cover 0).length_eq,length_append,length_append,
      length_map,length_map] at e
    omega
  · have eq := input.total
    rw [(cover 0).sum_eq,(cover 1).sum_eq,(cover 2).sum_eq,sum_append,sum_append,
      sum_append] at eq
    have := rows_sum bal
    omega

theorem read_matching (hd : (D 0).Nodup) (bal : ∀ t ∈ T, t.Balanced)
    (cover : ∀ i, (D i).Perm (T.map (col i))) :
    ∃ w : ℤ → ℤ, ((D 0).map w).Perm (D 1) ∧
      ((D 0).map (fun x => -(x+w x))).Perm (D 2) := by
  have inj := inj_on_of_nodup_map ((cover 0).nodup hd)
  have pick (x : ℤ) : ∃ y : ℤ, ∀ t ∈ T, col 0 t = x → y = col 1 t := by
    by_cases hx : x ∈ T.map (col 0)
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact ⟨_,fun t ht eq => congrArg (col 1) (inj hu ht eq.symm)⟩
    · exact ⟨0,fun t ht eq => (hx (mem_map.mpr ⟨t,ht,eq⟩)).elim⟩
  choose w hw using pick
  refine ⟨w,((cover 0).map w).trans (Perm.trans ?_ (cover 1).symm),
    ((cover 0).map _).trans (Perm.trans ?_ (cover 2).symm)⟩
  · rw [map_map]
    exact Perm.of_eq (map_congr_left (fun t ht => hw _ t ht rfl))
  · rw [map_map]
    apply Perm.of_eq
    apply map_congr_left
    intro t ht
    change -(col 0 t + w (col 0 t)) = col 2 t
    rw [hw _ t ht rfl]
    have eq : col 0 t + col 1 t + col 2 t = 0 := bal t ht
    omega

theorem centered_of_rows (solve : ∀ D, Targets r cap D →
    ∃ T : List Row, (∀ t ∈ T, t.Balanced) ∧ ∀ i, (D i).Perm (T.map (col i))) :
    Exchange.MatchCentered r cap := by
  intro a b c ha hb hc hab hac size bal
  obtain ⟨T,ok,cover⟩ := solve _ (targets ha hb hc hab hac size bal)
  exact read_matching (D := columns a b c) ha.1 ok cover

#print axioms Targets.residual
#print axioms centered_of_rows

end Cut.Tiles
