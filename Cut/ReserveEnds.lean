import Cut.ScheduleJoin

/-!
Choose all two-edge continuations of resting ends together. The
first payment is near F and the second near 2F. We trim one integer
from the top of each position interval to keep the bounds exact
when the last path count is not divisible by ten.
-/

namespace Cut.Opening.Prepare.Rest
open List

/-- Here k is the last free path count, not the component count. -/
structure Supply (G : Goal) (F k : ℕ) : Prop where
  simple : G.simple
  low : holes G.sums (F-3*k) (F+3*k) ≤ k/100
  high : holes G.sums (2*F-2*k) (2*F-k) ≤ k/100
  via : holes G.y (F-8*k/10) (F-7*k/10) ≤ k/100
  finish : holes G.marks (F-6*k/10) (F-5*k/10) ≤ k/100

structure Reserved (G : Goal) (F k : ℕ) (xs : List ℕ) (f g : ℕ → ℕ) : Prop where
  yBand : ∀ x ∈ xs, 10*F ≤ 10*f x+8*k ∧ 10*f x+7*k ≤ 10*F
  markBand : ∀ x ∈ xs, 10*F ≤ 10*g x+6*k ∧ 10*g x+5*k ≤ 10*F
  yNodup : (xs.map f).Nodup
  markNodup : (xs.map g).Nodup
  sumNodup : (xs.map (fun x => x+f x) ++ xs.map (fun x => g x+f x)).Nodup
  ySub : xs.map f ⊆ G.y
  markSub : xs.map g ⊆ G.marks
  sumSub : (xs.map (fun x => x+f x) ++ xs.map (fun x => g x+f x)) ⊆ G.sums

private def band (xs : List ℕ) (a b : ℕ) := Finset.Icc a b ∩ xs.toFinset

private theorem mem_band {xs : List ℕ} {a b x : ℕ} :
    x ∈ band xs a b ↔ (a ≤ x ∧ x ≤ b) ∧ x ∈ xs := by
  simp [band]

private theorem choices {xs zs : List ℕ} {a b c d i n k : ℕ}
    (size : 3*n+2*(k/100) ≤ b-a)
    (small : holes xs a b ≤ k/100) (paid : holes zs c d ≤ k/100)
    (shift : ∀ y, a ≤ y → y ≤ b-1 → c ≤ i+y ∧ i+y ≤ d) :
    3*n ≤ (menu (band xs a (b-1)) (band zs c d) i).card := by
  have eq (x y : ℕ) (us : List ℕ) :
      (Finset.Icc x y \ band us x y).card = holes us x y := by
    unfold band holes
    congr 1
    ext z
    simp
  have lost : holes xs a (b-1) ≤ holes xs a b := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_sdiff,Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1,by omega⟩,hx.2⟩
  have bound := menu_size (Y := band xs a (b-1)) (S := band zs c d) (u := i)
    (Finset.Icc a (b-1)) (Finset.Icc c d) (fun y hy =>
      Finset.mem_Icc.mpr (shift y (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2))
  rw [eq,eq,Nat.card_Icc] at bound
  omega

variable {G : Goal} {F k : ℕ} {xs : List ℕ}

/-- The two payment intervals are disjoint, so it suffices to
avoid repetitions within each interval in the row selection. -/
theorem Supply.reserve (h : Supply G F k) (deep : 100*k ≤ F) (big : 10000 ≤ k)
    (nd : xs.Nodup) (early : ∀ x ∈ xs, 100*x ≤ k) (few : 1000*xs.length ≤ k) :
    ∃ f g : ℕ → ℕ, Reserved G F k xs f g := by
  let Y := band G.y (F-8*k/10) (F-7*k/10-1)
  let X := band G.marks (F-6*k/10) (F-5*k/10-1)
  let lo := band G.sums (F-3*k) (F+3*k)
  let hi := band G.sums (2*F-2*k) (2*F-k)
  have dis : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have := (mem_band.mp ha).1
    have := (mem_band.mp hb).1
    omega
  have first (i : ℕ) (hit : i ∈ xs) : 3*xs.length ≤ (menu Y lo i).card := by
    have := early i hit
    exact choices (by omega) h.via h.low (by intro y hy hu; omega)
  have second (i : ℕ) (hit : i ∈ Y) : 3*xs.length ≤ (menu X hi i).card := by
    have := (mem_band.mp hit).1
    exact choices (by omega) h.finish h.high (by intro y hy hu; omega)
  obtain ⟨f,g,r⟩ := reserve_rows nd dis first second
  refine ⟨f,g,?_,?_,r.via,r.finish,r.sums,?_,?_,?_⟩
  · intro x hx
    have := (mem_band.mp (r.allowed x hx).1).1
    omega
  · intro x hx
    have := (mem_band.mp (r.allowed x hx).2.1).1
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (mem_band.mp (r.allowed x hx).1).2
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (mem_band.mp (r.allowed x hx).2.1).2
  · intro y hy
    rcases mem_append.mp hy with ha | hb
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      exact (mem_band.mp (r.allowed x hx).2.2.1).2
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
      exact (mem_band.mp (r.allowed x hx).2.2.2).2

#print axioms Supply.reserve

end Cut.Opening.Prepare.Rest
