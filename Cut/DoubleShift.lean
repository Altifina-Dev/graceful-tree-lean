import Cut.DoubleReduction

/-!
When just one endpoint is raised, an old length i becomes P+i or P-i.
The uppermost reserved value P+t can be reached only on the edge from
zero. A lower reserved value P-t is harmless if t is already paid.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

variable {A : Rooting V} {r : V → V} {g : V → ℕ}

def Bands (A : Rooting V) (g : V → ℕ) (D P t : ℕ) :=
  ∀ x, g x ≤ D ∨ g x = P ∨ g x = P+t ∨ g x = P-t ∧ Paid A g D P t

def Safe (A : Rooting V) (g : V → ℕ) (D P t : ℕ) (x y : V) :=
  g x = P+t → g y = 0 → Paid A g D P t

omit [Fintype V] in
theorem Paid.cross (large : 4*D < P) (limit : ∀ i, f i ≤ D)
    (bands : Bands A g D P t) (adj : A.graph.Adj x y)
    (hx : g x = P+f x) (hy : g y = f y) (safe : Safe A g D P t x y) :
    Paid A g D P (Nat.dist (f x) (f y)) := by
  have a := limit x
  have b := limit y
  have top : g x ≤ P+t := by
    rcases bands x with h|h|h|⟨h,_⟩ <;> omega
  by_cases zero : f x = f y
  · rw [zero,show Nat.dist (f y) (f y) = 0 by simp [Nat.dist]]
    exact Paid.zero
  by_cases done : Paid A g D P (Nat.dist (f x) (f y))
  · exact done
  apply Paid.move adj (by unfold Nat.dist; omega) (by unfold Nat.dist; omega)
  intro z hz
  rcases bands z with lo | same | up | ⟨down,paid⟩
  · unfold Nat.dist at hz; omega
  · unfold Nat.dist at hz; omega
  · have eq : Nat.dist (f x) (f y) = t := by unfold Nat.dist at hz ⊢; omega
    unfold Nat.dist at hz
    rw [eq] at done
    exact done (safe (by omega) (by omega))
  · have eq : Nat.dist (f x) (f y) = t := by unfold Nat.dist at hz ⊢; omega
    exact done (eq.symm ▸ paid)

omit [Fintype V] in
theorem Paid.lift (large : 4*D < P) (limit : ∀ i, f i ≤ D)
    (bands : Bands A g D P t) (adj : A.graph.Adj x y)
    (hx : g x = f x ∨ g x = P+f x) (hy : g y = f y ∨ g y = P+f y)
    (s : Safe A g D P t x y) (s' : Safe A g D P t y x) :
    Paid A g D P (Nat.dist (f x) (f y)) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Paid.edge adj (by rw [hx,hy])
  · rw [show Nat.dist (f x) (f y) = Nat.dist (f y) (f x) by unfold Nat.dist; omega]
    exact Paid.cross large limit bands adj.symm hy hx s'
  · exact Paid.cross large limit bands adj hx hy s
  · exact Paid.edge adj (by unfold Nat.dist; omega)

omit [Fintype V] in
theorem Small.recover (small : Small A r D f) (large : 4*D < P) (bands : Bands A g D P t)
    (good : ∀ x, r x = x → x ≠ A.root →
      (g x = f x ∨ g x = P+f x) ∧ (g (A.parent x) = f (A.parent x) ∨
        g (A.parent x) = P+f (A.parent x)) ∧ Safe A g D P t x (A.parent x) ∧
        Safe A g D P t (A.parent x) x) (x : V) :
    Paid A g D P (f x) := by
  by_cases zero : f x = 0
  · rw [zero]; exact Paid.zero
  obtain ⟨y,hy,ny,eq⟩ := small.pay x zero
  obtain ⟨h₁,h₂,s,s'⟩ := good y hy ny
  rw [← eq]
  exact Paid.lift large small.limit bands (A.adj_parent ny) h₁ h₂ s s'

#print axioms Small.recover

end Cut.Double
