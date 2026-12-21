import Cut.PileConclusion

/-!
Select a color class with both many sites and a large total supply.
If the more numerous class weighs too little, restore its piles
except for the largest pile. The other class then pays for the
restored vertices as well. This gives a finite replacement for
passing to a subsequence.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*}

def side (S : Finset V) (χ : V → Bool) (b : Bool) :=
  S.filter (fun v => χ v = b)

theorem side_mem {S : Finset V} {χ : V → Bool} {b : Bool} {v : V} :
    v ∈ side S χ b ↔ v ∈ S ∧ χ v = b := by simp [side]

theorem pick_side (S : Finset V) (χ : V → Bool) (w : V → ℕ) :
    ∃ b : Bool, (side S χ (!b)).card ≤ (side S χ b).card ∧
      (side S χ b).card + (side S χ (!b)).card = S.card ∧
      (∑ v ∈ side S χ b, w v) + (∑ v ∈ side S χ (!b), w v) = ∑ v ∈ S, w v := by
  have c := sum_filter_add_sum_filter_not S (fun v => χ v = true) (fun _ => 1 : V → ℕ)
  have e := sum_filter_add_sum_filter_not S (fun v => χ v = true) w
  simp only [Bool.not_eq_true] at c e
  simp only [sum_const,smul_eq_mul,mul_one] at c
  change (side S χ true).card + (side S χ false).card = S.card at c
  change (∑ v ∈ side S χ true, w v) + (∑ v ∈ side S χ false, w v) = _ at e
  rcases le_total (side S χ false).card (side S χ true).card with h|h
  · exact ⟨true,h,c,e⟩
  exact ⟨false,h,(add_comm _ _).trans c,(add_comm _ _).trans e⟩

theorem choose_sites {S : Finset V} (χ : V → Bool) (t w : V → ℕ)
    {x : V} (hx : x ∈ S) (off : ∀ v, v ≠ x → t v = w v)
    {C n : ℕ} (cp : 1 ≤ C) (np : 1 ≤ n)
    (plenty : (C + C*(1+C))*n ≤ ∑ v ∈ S, w v) :
    ∃ B : Finset V, ∃ d : Bool, B ⊆ S ∧ x ∈ B ∧
      B.card ≤ 2*(side B χ d).card ∧
      C*(n + ∑ v ∈ S \ B, t v) ≤ ∑ v ∈ side B χ d, w v := by
  obtain ⟨b,hb,hc,he⟩ := pick_side S χ w
  by_cases enough : C*n ≤ ∑ v ∈ side S χ b, w v
  · exact ⟨S,b,Subset.rfl,hx,by omega,by simpa using enough⟩
  let A := side S χ (!b)
  let B := insert x A
  have asub : A ⊆ S := filter_subset _ _
  have sub : A ⊆ side B χ (!b) := by
    intro v hv
    exact side_mem.mpr ⟨mem_insert_of_mem hv,(side_mem.mp hv).2⟩
  have pay : C*(1+C)*n ≤ ∑ v ∈ A, w v := by
    rw [add_mul] at plenty
    unfold A
    omega
  have apos : 0 < A.card := by
    by_contra! h
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have pos : 0 < C*(1+C)*n := by positivity
    simp [this] at pay
    omega
  refine ⟨B,!b,insert_subset hx asub,mem_insert_self _ _,?_,?_⟩
  · have := card_le_card sub
    have h : B.card ≤ A.card + 1 := card_insert_le _ _
    omega
  have lost : (∑ v ∈ S \ B, t v) ≤ ∑ v ∈ side S χ b, w v := by
    have fall (v) (hv : v ∈ S \ B) : v ∈ side S χ b ∧ v ≠ x := by
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hv
      have hh := not_or.mp (mt mem_insert.mpr hn)
      have hd : χ v ≠ (!b) := fun h => hh.2 (side_mem.mpr ⟨hs,h⟩)
      exact ⟨side_mem.mpr ⟨hs,by simpa using hd⟩,hh.1⟩
    rw [sum_congr rfl (fun v hv => off v (fall v hv).2)]
    exact sum_le_sum_of_subset (fun v hv => (fall v hv).1)
  apply le_trans _ (sum_le_sum_of_subset sub)
  apply le_trans _ pay
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left C (Nat.add_le_add_left (lost.trans (le_of_not_ge enough)) n)

end Cut.Piles
