import Cut.BalanceDepthRows

/-! Resolve the absolute value on each internal edge by keeping both signs. -/

namespace Cut.BalanceDepth
namespace Row

open Function ScaleHigh

variable {V : Type*}

def signed (a : Bool) (t : V → ℤ) : Row V → ℤ
  | .single x _ _ d => t x + d
  | .internal x y => if a then t x - t y else t y - t x

theorem realize (r : Row V) (t : V → ℤ) :
    ∃ a, r.signed a t = (r.entry t).depth := by
  cases r with
  | single => exact ⟨true,rfl⟩
  | internal x y =>
    rcases le_total (t y) (t x) with h | h
    · exact ⟨true,(abs_of_nonneg (sub_nonneg.mpr h)).symm⟩
    exact ⟨false,by simp [signed,entry,abs_of_nonpos (sub_nonpos.mpr h)]⟩

variable [DecidableEq V]

def coeff (a : Bool) (z : V) : Row V → ℤ
  | .single x .. => if x = z then 1 else 0
  | .internal x y =>
    (if a then 1 else -1) * ((if x = z then 1 else 0) - (if y = z then 1 else 0))

theorem linear (r : Row V) (a : Bool) (t : V → ℤ) (z : V) (w : ℤ) :
    r.signed a (update t z w) = r.signed a t + r.coeff a z * (w - t z) := by
  cases r with
  | single x =>
    by_cases h : x = z
    · subst x
      simp [signed,coeff]
      omega
    · simp [signed,coeff,h]
  | internal x y =>
    by_cases hx : x = z <;> by_cases hy : y = z <;> cases a <;>
      simp [signed,coeff,update_apply,hx,hy]

private theorem differ (x y z : V) (hne : y ≠ z) (i h a b : Bool) (d : ℤ)
    (e : ∀ w, (single x i h d).coeff a w = (internal y z).coeff b w) : False := by
  have p := e y
  have q := e z
  cases b <;> simp [coeff,hne,hne.symm] at p q <;> split_ifs at *

variable {C : Type*} [Fintype V] [DecidableEq C] {f : Frame V C} {S : ℤ} {L : ℕ}

theorem local_coeff (u : f.Good S L) (a : Bool) (x : V)
    {r : Row V} (hr : r ∈ f.rows) (h : r.coeff a x ≠ 0) :
    r ∈ f.localRows (f.block x) := by
  refine Frame.mem_local.mpr ⟨hr,?_⟩
  cases r with
  | single y =>
    by_cases e : y = x
    · rw [e]; rfl
    simp [coeff,e] at h
  | internal y z =>
    have e := (u.inside _ _ (Frame.mem_internal hr)).1
    by_cases p : y = x
    · rw [p]; rfl
    by_cases q : z = x
    · subst x
      exact e
    simp [coeff,p,q] at h

theorem forced (u : f.Good S L) {r s : Row V} (hr : r ∈ f.rows) (hs : s ∈ f.rows)
    (l : r.lane = s.lane) {t : V → ℤ} (e : r.entry t = s.entry t)
    {a b : Bool} (k : ∀ w, r.coeff a w = s.coeff b w) : r = s := by
  have sep {x y : V} (p : internal x y ∈ f.rows) : x ≠ y := by
    obtain ⟨_,i,j⟩ := u.inside _ _ (Frame.mem_internal p)
    rintro rfl
    simp [i] at j
  cases r with
  | single x i h d =>
    cases s with
    | single y j g c =>
      have m := k x
      by_cases p : y = x
      · subst y
        simp [lane,entry] at l e
        rw [l.1,e.1,e.2]
      simp [coeff,p] at m
    | internal y z => exact (differ _ _ _ (sep hs) _ _ _ _ _ k).elim
  | internal x y =>
    cases s with
    | single => exact (differ _ _ _ (sep hr) _ _ _ _ _ (fun w => (k w).symm)).elim
    | internal z w =>
      obtain ⟨_,i,j⟩ := u.inside _ _ (Frame.mem_internal hr)
      obtain ⟨_,p,q⟩ := u.inside _ _ (Frame.mem_internal hs)
      have zx : z = x := by
        by_contra bad
        have wx : w ≠ x := by rintro rfl; simp [q] at i
        have m := k x
        cases a <;> simp [coeff,bad,wx,(sep hr).symm] at m
      have wy : w = y := by
        by_contra bad
        have zy : z ≠ y := by rintro rfl; simp [p] at j
        have m := k y
        cases a <;> simp [coeff,bad,zy,sep hr] at m
      rw [zx,wy]

#print axioms forced

end Row
end Cut.BalanceDepth
