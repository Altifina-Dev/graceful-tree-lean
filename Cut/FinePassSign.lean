import Cut.FineOpenBase

/-!
Each inner auxiliary path starts and ends on the same side of the
cut. Its parity therefore detects whether it contains its one allowed
exception. We record the side of this exception by a signed sum.
-/

namespace Cut.Join

open List Exchange G57

def balance (c : ℕ) (es : List Edge) : ℤ :=
  ((es.filter (missed c)).map fun e => if e.1 ≤ c then (1:ℤ) else -1).sum

def charge (c : ℕ) (aux : Paths) (y : Aux) := balance c (piece aux (true,y))

def Signed (w : Aux → ℤ) (ys : List Aux) : Prop :=
  (ys.map w).sum = 0 ∧
  ∀ y ∈ ys, -1 ≤ w y ∧ w y ≤ 1 ∧ (y.value % 2 = 0 ↔ w y = 0)

theorem balance_append (c : ℕ) (es fs : List Edge) :
    balance c (es ++ fs) = balance c es + balance c fs := by
  simp only [balance,filter_append,map_append,sum_append]

theorem balance_flat (c : ℕ) {α : Type} (l : List α) (f : α → List Edge) :
    balance c (l.flatMap f) = (l.map (fun x => balance c (f x))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [flatMap_cons,balance_append,ih,map_cons,sum_cons]

theorem Walk.miss_parity {x y c : ℕ} {es : List Edge} (h : Walk x y es) :
    (shade c x + shade c y + (es.filter (missed c)).length) % 2 = es.length % 2 := by
  induction es generalizing x with
  | nil =>
    simp only [Walk,map_nil,nil_append,cons.injEq] at h
    rw [h.1]
    simp only [filter_nil,length_nil]
    omega
  | cons e es ih =>
    simp only [Walk,map_cons,cons_append,cons.injEq] at h
    have := ih h.2
    rw [h.1,length_cons,filter_cons]
    split
    · rename_i he
      have eq : shade c e.1 = shade c e.2 := by
        simp only [missed,decide_eq_true_eq] at he
        unfold shade
        split <;> split <;> omega
      rw [eq,length_cons]
      omega
    · rename_i he
      have eq : shade c e.1 + shade c e.2 = 1 := by
        simp only [missed,decide_eq_true_eq] at he
        unfold shade
        split <;> split <;> omega
      omega

variable {m k K D h N A B n₁ n₂ r : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {cs : List Link} {xs ys : List Aux} {stem aux : Paths} {a b : ℕ → ℕ}

theorem Fine.signed (fine : Fine u.cut r ys aux)
    (forest : Forest u stem aux cs xs ys a b)
    (inner : (available cs ys true).Perm (range (2*k-1))) :
    Signed (charge u.cut aux) ys := by
  constructor
  · exact (balance_flat u.cut ys (fun y => piece aux (true,y))).symm.trans fine.balanced
  · intro y hy
    obtain ⟨walk,len⟩ := forest.paths (true,y) (mem_append_right _ (mem_map.mpr ⟨_,hy,rfl⟩))
    have bound (z : ℕ) (hz : z ∈ y.marks) : z < 2*k-1 :=
      mem_range.mp (inner.subset (mem_append_right _ (mem_flatMap.mpr ⟨_,hy,hz⟩)))
    have he := walk.miss_parity (c := u.cut)
    dsimp only at he len
    rw [len,u.shade_mark _ (bound _ (by simp [Aux.marks])),
      u.shade_mark _ (bound _ (by simp [Aux.marks]))] at he
    have hf := fine.few y hy
    unfold charge balance
    generalize (piece aux (true,y)).filter (missed u.cut) = es at *
    match es with
    | [] =>
      simp only [length_nil,Bool.toNat_true] at he
      have hy₀ : y.value % 2 = 0 := by omega
      simp [hy₀]
    | [e] =>
      simp only [length_cons,length_nil,Bool.toNat_true,map_cons,map_nil,sum_cons,sum_nil] at *
      split <;> omega
    | _ :: _ :: _ => simp at hf

theorem Signed.credited {c : ℕ} (h : Signed (charge c aux) ys) (t : ℕ) :
    Signed (charge c aux) (ys.map (Aux.add t)) := by
  constructor
  · rw [map_map]
    exact h.1
  · intro y hy
    obtain ⟨y,hy₀,rfl⟩ := mem_map.mp hy
    obtain ⟨lo,hi,par⟩ := h.2 y hy₀
    refine ⟨lo,hi,?_⟩
    change (y.value + 2*t) % 2 = 0 ↔ charge c aux y = 0
    omega

#print axioms Fine.signed
#print axioms Signed.credited

end Cut.Join
