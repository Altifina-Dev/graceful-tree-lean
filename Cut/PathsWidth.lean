import Cut.PathsCost

/-!
Comparison with the width of the full free lists. Reserved payments may
fall far below the cutoff. Their loss is bounded separately. For the
unreserved tails only the local cutoff discrepancy enters.
-/

namespace Cut.Opening
open List Exchange

private theorem cap_sum_le {t e : ℕ} {xs : List ℕ}
    (h : ∀ i ∈ xs, t ≤ i+e) :
    0 ≤ capped t xs ∧ capped t xs ≤ (e : ℤ)*xs.length := by
  induction xs with
  | nil => simp [capped]
  | cons i xs ih =>
    have he := h i (mem_cons_self ..)
    have ht := ih (fun j hj => h j (mem_cons_of_mem _ hj))
    unfold capped at ht ⊢
    rw [map_cons,sum_cons,length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,cap]
    omega

private theorem cap_tail {t e : ℕ} {xs : List ℕ} (hd : xs.Nodup)
    (h : ∀ i ∈ xs, t ≤ i+e) :
    0 ≤ capped t xs ∧ capped t xs ≤ (e : ℤ)*e := by
  let ys := xs.filter (· < t)
  have he : capped t xs = capped t ys := by
    unfold ys capped
    clear hd h
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases hp : i < t
      · simp [hp,ih]
      · simp [hp,ih,show cap t i = 0 by unfold cap; omega]
  have sub : ys ⊆ interval (t-e) e := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have := h i hi
    have := of_decide_eq_true hp
    exact mem_interval_iff.mpr (by omega)
  have hd' : ys.Nodup := hd.filter _
  have len := (subperm_of_subset hd' sub).length_le
  rw [interval,length_map,length_range] at len
  rw [he]
  have k := cap_sum_le (xs := ys) (t := t) (e := e) (fun _ hi => h _ (mem_filter.mp hi).1)
  exact ⟨k.1,k.2.trans (by exact_mod_cast Nat.mul_le_mul_left e len)⟩

private theorem cap_perm {xs ys zs : List ℕ} (h : xs.Perm (ys ++ zs)) (t : ℕ) :
    capped t xs = capped t ys+capped t zs := by
  unfold capped
  rw [(h.map _).sum_eq,map_append,sum_append]

/-- Comparison lists may extend arbitrarily far beyond the required
prefixes. X has already passed t. In Y and the payments the remaining
unreserved ranks need only come within e units below the cutoff. -/
structure Tails (t e : ℕ) (s : Boundary) (x y z xs ys zs reserved : List ℕ) : Prop where
  xRanks : x.Perm (s.x ++ xs)
  yRanks : y.Perm (s.y ++ ys)
  payments : z.Perm (s.sums ++ (zs ++ reserved))
  count : reserved.length ≤ 2*s.held.length
  xBound : ∀ i ∈ xs, t ≤ i
  yBound : ∀ i ∈ ys, t ≤ i+e
  zBound : ∀ i ∈ zs, 2*t ≤ i+e
  yDistinct : ys.Nodup
  zDistinct : zs.Nodup

variable {t l e : ℕ} {s : Boundary} {x y z xs ys zs reserved prefixX extra dummy : List ℕ}

theorem Tails.width (h : Tails t e s x y z xs ys zs reserved) :
    let W := widthAt t x y z
    let V := widthAt t s.x s.y s.sums
    W-2*(e : ℤ)*e ≤ V ∧ V ≤ W+(e : ℤ)*e+4*t*s.held.length := by
  intro W V
  have hx := cap_sum_le (xs := xs) (t := t) (e := 0) h.xBound
  have hy := cap_tail h.yDistinct h.yBound
  have hz := cap_tail h.zDistinct h.zBound
  have hr := cap_sum_le (xs := reserved) (t := 2*t) (e := 2*t) (by intro i _; omega)
  have hlen : (2*t : ℤ)*reserved.length ≤ 2*t*(2*s.held.length) := by
    exact_mod_cast Nat.mul_le_mul_left (2*t) h.count
  unfold W V widthAt
  rw [cap_perm h.xRanks,cap_perm h.yRanks,cap_perm h.payments,cap_perm (Perm.refl (zs ++ reserved))]
  push_cast at hx hr ⊢
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,hr.1,hr.2,hlen]

theorem TrialRanks.full_cost (h : TrialRanks t l e s prefixX extra dummy)
    (f : Tails t e s x y z xs ys zs reserved) :
    let W := widthAt t x y z
    let A := -excess s.x s.y s.sums (s.held ++ s.active)
    let E := 4*(l : ℤ)*e+5*(e : ℤ)*e+6*t*s.held.length
    W-(l : ℤ)*l-E ≤ A ∧ A ≤ W-(l : ℤ)*l+E := by
  intro W A E
  have hw := f.width
  have hc := h.cost
  dsimp only at hw hc
  unfold W A E
  have h₁ : 0 ≤ (t : ℤ)*s.held.length := by positivity
  have h₂ : 0 ≤ (e : ℤ)*e := by positivity
  constructor <;> linarith only [hw.1,hw.2,hc.1,hc.2,h₁,h₂]

#print axioms Tails.width
#print axioms TrialRanks.full_cost

end Cut.Opening
