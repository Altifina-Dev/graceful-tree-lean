import Cut.PortPartners

/-!
Run the two-partner construction on the concatenated list of terminals.
In each column the resulting list of auxiliary requests has twice the
common length. The sum condition follows by adding the row equations.
-/

namespace Cut.Fibers
open List Tiles

variable {K : ℤ} {s : ℕ} {term : Fin 3 → List ℤ} {damaged : Fin 3 → Finset ℤ}

private abbrev Job := Fin 3 × ℤ

private def jobs (term : Fin 3 → List ℤ) : List Job :=
  (term 0).map (fun x => (0,x)) ++ (term 1).map (fun x => (1,x)) ++
    (term 2).map (fun x => (2,x))

private def given (c : Fin 3) : List Job → List ℤ
  | [] => []
  | (i,x) :: ts => if i = c then x :: given c ts else given c ts

private theorem given_append (c : Fin 3) (S T : List Job) :
    given c (S ++ T) = given c S ++ given c T := by
  induction S with
  | nil => rfl
  | cons j S ih =>
    obtain ⟨i,x⟩ := j
    rw [cons_append,given,given,ih]
    split <;> rfl

private theorem given_one (i c : Fin 3) (xs : List ℤ) :
    given c (xs.map (fun x => (i,x))) = if i = c then xs else [] := by
  induction xs with
  | nil => simp [given]
  | cons x xs ih =>
    rw [map_cons,given,ih]
    split <;> rfl

private theorem given_jobs (c : Fin 3) :
    given c (jobs term) = term c := by
  rcases col_cases c with rfl | rfl | rfl <;> simp [jobs,given_append,given_one]

private theorem work (hk : 10^10 ≤ K)
    (hd : ∀ c, ((damaged c).card : ℤ) ≤ K/1000000)
    (S : List Job) (short : (S.length : ℤ) ≤ K/1000000)
    (bound : ∀ j ∈ S, |j.2| ≤ K) :
    ∃ (L : List Row) (req : Fin 3 → List ℤ), L.length = S.length ∧
      (∀ a ∈ L, a.Balanced) ∧ ∀ c,
      (L.map (col c)).Perm (given c S ++ req c) ∧ (req c).Nodup ∧
        ∀ x ∈ req c, |x| ≤ K ∧ Clear x ∧ x ∉ damaged c := by
  induction S with
  | nil => exact ⟨[],fun _ => [], rfl, by simp, by simp [given]⟩
  | cons j S ih =>
    obtain ⟨i,x⟩ := j
    rw [length_cons] at short
    obtain ⟨L,req,size,balanced,columns⟩ := ih (by omega)
      (fun j hj => bound j (mem_cons_of_mem _ hj))
    have cap (c) : ((req c).length : ℤ) ≤ K/1000000 := by
      have := (columns c).1.length_eq
      rw [length_append,length_map,size] at this
      omega
    obtain ⟨a,ok,eq,fresh⟩ := new_row i hk (bound _ mem_cons_self) hd cap
    let ask (c : Fin 3) := if i = c then req c else col c a :: req c
    refine ⟨a :: L,ask,by rw [length_cons,length_cons,size],?_,?_⟩
    · intro b hb
      rcases mem_cons.mp hb with rfl | h
      · exact ok
      · exact balanced b h
    · intro c
      obtain ⟨perm,nd,ok'⟩ := columns c
      rw [given,map_cons]
      unfold ask
      by_cases h : i = c
      · subst c
        rw [if_pos rfl,if_pos rfl,eq,cons_append]
        exact ⟨perm.cons _,nd,ok'⟩
      · rw [if_neg h,if_neg h]
        obtain ⟨b,good,hd',new⟩ := fresh c h
        refine ⟨(perm.cons _).trans perm_middle.symm,nodup_cons.mpr ⟨new,nd⟩,?_⟩
        intro z hz
        rcases mem_cons.mp hz with rfl | hz
        · exact ⟨b,good,hd'⟩
        · exact ok' z hz

theorem row_sums {L : List Row} (balanced : ∀ a ∈ L, a.Balanced) :
    (L.map (col 0)).sum + (L.map (col 1)).sum + (L.map (col 2)).sum = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h : col 0 a + col 1 a + col 2 a = 0 := balanced a mem_cons_self
    have := ih (fun b hb => balanced b (mem_cons_of_mem _ hb))
    simp only [map_cons,sum_cons]
    omega

theorem terminal_requests (hk : 10^10 ≤ K) (small : 10000000*(s : ℤ) ≤ K)
    (hd : ∀ c, ((damaged c).card : ℤ) ≤ K/1000000)
    (len : ∀ c, (term c).length = s)
    (bounds : ∀ c, ∀ x ∈ term c, |x| ≤ K)
    (total : (term 0).sum + (term 1).sum + (term 2).sum = 0) :
    ∃ (L : List Row) (req : Fin 3 → List ℤ), (∀ a ∈ L, a.Balanced) ∧
      (∀ c, (L.map (col c)).Perm (term c ++ req c)) ∧
      (∀ c, (req c).length = 2*s) ∧ (∀ c, (req c).Nodup) ∧
      (req 0).sum + (req 1).sum + (req 2).sum = 0 ∧
      ∀ c, ∀ x ∈ req c, |x| ≤ K ∧ Clear x ∧ x ∉ damaged c := by
  have count : (jobs term).length = 3*s := by simp [jobs,len]; omega
  have bound (j : Job) (hj : j ∈ jobs term) : |j.2| ≤ K := by
    simp only [jobs,mem_append,mem_map] at hj
    rcases hj with (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩
    · exact bounds _ _ hx
    · exact bounds _ _ hx
    · exact bounds _ _ hx
  obtain ⟨L,req,size,ok,cols⟩ := work hk hd (jobs term) (by omega) bound
  simp only [given_jobs] at cols
  refine ⟨L,req,ok,fun c => (cols c).1,?_,fun c => (cols c).2.1,?_,fun c => (cols c).2.2⟩
  · intro c
    have := (cols c).1.length_eq
    rw [length_append,length_map,size,count,len] at this
    omega
  · have eq := row_sums ok
    rw [(cols 0).1.sum_eq,(cols 1).1.sum_eq,(cols 2).1.sum_eq,sum_append,sum_append,
      sum_append] at eq
    omega

#print axioms terminal_requests

end Cut.Fibers
