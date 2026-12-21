import Cut.MixRepairOrders

/-!
Insert three padding rows before making the terminal requests.
This gives a common request count of at least three, including
when there are no terminals. Each borrowed value occurs only once
in its column.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

def Available (K : ℤ) (ok : Admissible) (e : Edge) (xs : List ℤ) :=
  xs.Nodup ∧ ∀ x ∈ xs, Within K x ∧ ok e x

variable {path : Bool} {K : ℤ} {s n : ℕ} {S : Pot} {ok : Admissible} {term : Orders}

private theorem add_available {used : Orders} {e : Edge} {x : ℤ}
    (h : Available K ok e (used e)) (ready : Ready K ok used e x) :
    Available K ok e (x::used e) := by
  refine ⟨nodup_cons.mpr ⟨ready.2.2,h.1⟩,?_⟩
  intro u hu
  rcases mem_cons.mp hu with rfl|m
  · exact ⟨ready.1,ready.2.1⟩
  exact h.2 u m

private theorem pads (hk : 10 ≤ K) (h : Rich n K (edges path) ok)
    {r : ℕ} (size : r ≤ n) :
    ∃ fs : List Pot, fs.length = r ∧
      ∀ e ∈ edges path, Available K ok e (fs.map (read e)) := by
  induction r with
  | zero => exact ⟨[],rfl,by simp [Available]⟩
  | succ r ih =>
    obtain ⟨fs,sz,good⟩ := ih (by omega)
    have cap (e : Edge) (_ : e ∈ edges path) : (fs.map (read e)).length ≤ n := by
      rw [length_map,sz]
      omega
    obtain ⟨f,live⟩ := padding (used := fun e => fs.map (read e)) hk h cap
    exact ⟨f::fs,by rw [length_cons,sz],fun e he =>
      add_available (used := fun e => fs.map (read e)) (good e he) (live e he)⟩

private theorem cover_each (hk : 10 ≤ K) (h : Rich n K (edges path) ok) (js : List Port)
    (size : js.length+3 ≤ n) (good : ∀ u ∈ js, u.1 ∈ edges path ∧ Within K u.2) :
    ∃ (fs : List Pot) (req : Orders), fs.length = js.length+3 ∧ ∀ e ∈ edges path,
      (fs.map (read e)).Perm (extract e js ++ req e) ∧ Available K ok e (req e) := by
  induction js with
  | nil =>
    obtain ⟨fs,sz,ok⟩ := pads hk h (r := 3) size
    exact ⟨fs,fun e => fs.map (read e),sz,fun e he => ⟨Perm.refl _,ok e he⟩⟩
  | cons u js ih =>
    obtain ⟨d,x⟩ := u
    rw [length_cons] at size
    obtain ⟨fs,req,sz,cols⟩ := ih (by omega) (fun u m => good u (mem_cons_of_mem _ m))
    have cap (e : Edge) (he : e ∈ edges path) : (req e).length ≤ n := by
      have := (cols e he).1.length_eq
      rw [length_map,length_append,sz] at this
      omega
    obtain ⟨m,l⟩ := good _ mem_cons_self
    obtain ⟨f,eq,ready⟩ := companion hk h cap m l
    let ask (e : Edge) := if d = e then req e else read e f :: req e
    refine ⟨f::fs,ask,by rw [length_cons,length_cons,sz],?_⟩
    intro e he
    obtain ⟨perm,avail⟩ := cols e he
    rw [map_cons,extract_cons]
    unfold ask
    by_cases same : d = e
    · subst d
      rw [if_pos rfl,if_pos rfl,cons_append]
      change read e f = x at eq
      rw [eq]
      exact ⟨perm.cons _,avail⟩
    · rw [if_neg same,if_neg same]
      exact ⟨(perm.cons _).trans perm_middle.symm,add_available avail (ready _ he (Ne.symm same))⟩

theorem borrow (hk : 10 ≤ K) (h : Rich (6*s+3) K (edges path) ok)
    (bal : Balanced path term s S) (small : Small path K term) :
    ∃ (fs : List Pot) (req : Orders) (r : ℕ) (U : Pot),
      3 ≤ r ∧ r ≤ 6*s+3 ∧ Balanced path req r U ∧ ∀ e ∈ edges path,
      (fs.map (read e)).Perm (term e ++ req e) ∧ Available K ok e (req e) := by
  have len := collect_length (xs := term) (fun e he => (bal e he).1)
  have size : (collect (edges path) term).length+3 ≤ 6*s+3 := by
    rw [len]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (edges_le path)) _
  have good (z : Port) (hz : z ∈ collect (edges path) term) :
      z.1 ∈ edges path ∧ Within K z.2 :=
    ⟨(mem_collect.mp hz).1,small _ (mem_collect.mp hz).1 _ (mem_collect.mp hz).2⟩
  obtain ⟨fs,req,sz,cols⟩ := cover_each hk h _ size good
  have per (e : Edge) (he : e ∈ edges path) :
      (fs.map (read e)).Perm (term e ++ req e) := by
    simpa only [extract_collect (edges_nodup path),if_pos he] using (cols e he).1
  have ge : 1 ≤ (edges path).length := by cases path <;> decide
  have lower := Nat.mul_le_mul_right s ge
  rw [Nat.one_mul] at lower
  exact ⟨fs,req,_,_,by omega,by omega,bal.subtract per,fun e he => ⟨per e he,(cols e he).2⟩⟩

theorem rotate_terminals (hk : 10 ≤ K) (h : Rich (6*s+3) K (edges path) ok)
    (bal : Balanced path term s S) (small : Small path K term) :
    ∃ fs A B : List Pot, ∀ e ∈ edges path,
      ((fs ++ B).map (read e)).Perm (term e ++ A.map (read e)) ∧
      (A.map (read e)).Nodup ∧ ∀ x ∈ A.map (read e), ok e x ∧ Within (6*K) x := by
  obtain ⟨fs,req,r,U,lo,hi,q,cols⟩ := borrow hk h bal small
  obtain ⟨A,B,res⟩ := distinct_rotation (S := U) (req := req) lo hk (oriented path)
    (edges_nodup path) (edges_le path) (edges_deg path)
    (fun e he => ⟨(q _ he).1,(q _ he).2,fun x hx => ((cols e he).2.2 _ hx).1⟩)
    (fun e he => (cols e he).2.1) (fun e he x hx => ((cols e he).2.2 _ hx).2) (rich_weaken h hi)
  refine ⟨fs,A,B,fun e he => ⟨?_,(res e he).2⟩⟩
  rw [map_append]
  refine ((cols _ he).1.append_right _).trans ?_
  rw [append_assoc]
  exact (res e he).1.symm.append_left _

#print axioms borrow
#print axioms rotate_terminals

end Cut.MixRepair
