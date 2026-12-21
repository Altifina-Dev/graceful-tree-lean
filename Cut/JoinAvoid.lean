import Cut.JoinInner

/-!
Avoiding old positions when placing two exceptions at a time.
Candidate offsets move in opposite directions with stride 2g, so each
old position forbids at most one candidate for each new endpoint.
-/

namespace Cut.Join.Grid

open Finset

variable {g : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {bad : List ℕ}

def Apart (g : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → separated (2*g) (f x) (f y)

theorem Apart.sub {A : Finset ℕ} (h : Apart g S f) (ha : A ⊆ S) : Apart g A f :=
  fun x hx y hy => h x (ha hx) y (ha hy)

theorem Apart.avoid_one (h : Apart g S f) (z : ℕ) :
    ∃ A ⊆ S, S.card ≤ A.card + 1 ∧ ∀ x ∈ A, separated g (f x) z := by
  classical
  let good := fun x => separated g (f x) z
  have hc : (S.filter (fun x => ¬good x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    by_contra hn
    have := h x hx y hy hn
    unfold good separated at *
    omega
  have := filter_card_add_filter_neg_card_eq_card (s := S) good
  exact ⟨S.filter good,filter_subset _ _,by omega,fun _ hx => (mem_filter.mp hx).2⟩

theorem Apart.avoid (h : Apart g S f) (bad : List ℕ) :
    ∃ A ⊆ S, S.card ≤ A.card + bad.length ∧ ∀ x ∈ A, ∀ z ∈ bad, separated g (f x) z := by
  induction bad generalizing S with
  | nil => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | cons z zs ih =>
    obtain ⟨A,ha,ca,sa⟩ := h.avoid_one z
    obtain ⟨B,hb,cb,sb⟩ := ih (h.sub ha)
    refine ⟨B,Subset.trans hb ha,by rw [List.length_cons]; omega,?_⟩
    intro x hx t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact sa _ (hb hx)
    · exact sb _ hx _ ht

theorem avoid_all {fs : List (ℕ → ℕ)} (h : ∀ f ∈ fs, Apart g S f)
    (room : fs.length * bad.length < S.card) :
    ∃ x ∈ S, ∀ f ∈ fs, ∀ z ∈ bad, separated g (f x) z := by
  induction fs generalizing S with
  | nil =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨x,hx,by simp⟩
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨A,ha,ca,sa⟩ := hf.avoid bad
    rw [List.length_cons,Nat.succ_mul] at room
    obtain ⟨x,hx,good⟩ := ih (S := A) (fun f hm => (hs f hm).sub ha) (by omega)
    exact ⟨x,ha hx,List.forall_mem_cons.mpr ⟨sa x hx,good⟩⟩

abbrev Exception := ℕ × ℕ

def tips (base : ℕ) (e : Exception) := [base+e.1,base+e.1+e.2]

def far (base g : ℕ) (e : Exception) (bad : List ℕ) :=
  ∀ x ∈ tips base e, ∀ z ∈ bad, separated g x z

def band (k : ℕ) (e : Exception) := 19*k ≤ 10*e.1 ∧ e.1+e.2 ≤ 5*k

theorem pair_offsets {k d mean extra : ℕ} (base : ℕ) (gpos : 0 < g)
    (lo : 2*k ≤ mean) (hi : 10*mean ≤ 41*k) (e : extra ≤ 2)
    (room : 100*(d+g+2+2*g*(4*bad.length)) ≤ k) :
    ∃ x y : ℕ, x+y = 2*mean+extra ∧ band k (x,d+1) ∧ band k (y,d+2) ∧
      far base g (x,d+1) bad ∧ far base g (y,d+2) bad ∧
      far base g (x,d+1) (tips base (y,d+2)) := by
  let s := range (4*bad.length+1)
  let r := fun j => d+g+2+2*g*j
  let a := fun j => base+(mean+r j)
  let b := fun j => base+(mean+extra-r j)
  let fs := [a,fun j => a j+(d+1),b,fun j => b j+(d+2)]
  have bound (j) (hj : j ∈ s) : 100*r j ≤ k := by
    have := Nat.mul_le_mul_left (2*g) (show j ≤ 4*bad.length from Nat.le_of_lt_succ (mem_range.mp hj))
    unfold r
    omega
  have step (i j) (hlt : i < j) : r i + 2*g ≤ r j := by
    have := Nat.mul_le_mul_left (2*g) hlt
    rw [Nat.mul_succ] at this
    unfold r
    omega
  have apart (f) (hf : f ∈ fs) : Apart g s f := by
    intro i hi' j hj hn
    have h₁ := bound i hi'
    have h₂ := bound j hj
    have h₃ : r i + 2*g ≤ r j ∨ r j + 2*g ≤ r i :=
      (Nat.lt_or_gt_of_ne hn).imp (step i j) (step j i)
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp only [a,b,separated] <;> omega
  obtain ⟨j,hj,safe⟩ := avoid_all (bad := bad) apart (by simp [fs,s])
  have le := bound j hj
  have ge : d+g+2 ≤ r j := Nat.le_add_right _ _
  refine ⟨mean+r j,mean+extra-r j,by omega,by unfold band; dsimp; omega,
    by unfold band; dsimp; omega,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact safe a (by simp [fs])
    · rw [List.mem_singleton] at hx
      subst x
      exact safe (fun j => a j+(d+1)) (by simp [fs])
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact safe b (by simp [fs])
    · rw [List.mem_singleton] at hx
      subst x
      exact safe (fun j => b j+(d+2)) (by simp [fs])
  · simp only [far,tips,List.mem_cons,List.not_mem_nil,or_false,separated]
    intro x hx y hy
    omega

#print axioms avoid_all
#print axioms pair_offsets

end Cut.Join.Grid
