import Cut.Pairing

namespace Cut.Spider
open List

variable {as : Arms} {c N a l : ℕ}

theorem mass_perm {xs ys : List ℕ} (h : xs.Perm ys) (w : ℕ → ℤ) :
    mass (xs.map w) = mass (ys.map w) := ((h.map w).map _).sum_eq

theorem Labeled.vertex_mass (h : Labeled as c N) {w : ℕ → ℤ} (hc : w c = 0) :
    mass (as.flatten.map w) = mass ((range (N+1)).map w) := by
  rw [← mass_perm h.vertices, map_cons,mass_cons,hc]
  simp

theorem endpoint_bound (xs : List ℕ) {u : ℕ} {e : Pair} (hu : u ≤ N)
    (hs : ∀ i ∈ xs, i ≤ N) (he : e ∈ chain u xs) : e.1 ≤ N ∧ e.2 ≤ N := by
  induction xs generalizing u with
  | nil => simp [chain] at he
  | cons v vs ih =>
    obtain ⟨hv,rest⟩ := forall_mem_cons.mp hs
    rw [chain] at he
    rcases mem_cons.mp he with h | h
    · subst e; exact ⟨hu,hv⟩
    · exact ih hv rest h

theorem Labeled.ends (h : Labeled as c N) {e : Pair} (he : e ∈ links c as) :
    e.1 ≤ N ∧ e.2 ≤ N := by
  obtain ⟨xs,hx,he⟩ := mem_flatMap.mp he
  have H (v) (hv : v ∈ c :: as.flatten) : v ≤ N :=
    Nat.le_of_lt_succ (mem_range.mp (h.vertices.mem_iff.mp hv))
  exact endpoint_bound xs (H c (mem_cons_self ..))
    (fun i hi => H i (mem_cons_of_mem _ (mem_flatten.mpr ⟨xs,hx,hi⟩))) he

theorem exterior (h : Labeled as c N) (hl : 1 ≤ l)
    (len : ∀ xs ∈ as, xs.length ≤ l) :
    2*((min c (N-c) : ℕ) + 1 : ℤ) ≤ 3 * bound l := by
  have hc : c < N+1 := mem_range.mp (h.vertices.mem_iff.mp (mem_cons_self ..))
  let t := min c (N-c)
  have ht : 2*t ≤ N := by unfold t; omega
  have hw : outer N t c = 0 := by unfold outer ramp t; omega
  have hx := outer_mass ht
  rw [← h.vertex_mass hw] at hx
  have hy := long_mass ht
  rw [← mass_perm h.edges] at hy
  have H := measure hl len _ _ (fun _ => false) hw hx hy
    (by intros; unfold long ramp; omega) (by intros; unfold long ramp; omega)
    (fun _ he _ => outer_edge (h.ends he).1 (h.ends he).2)
  simpa [t] using H

theorem interior (h : Labeled as c N) (ha : a ≤ N) (hl : 1 ≤ l)
    (len : ∀ xs ∈ as, xs.length ≤ l) :
    2*((fromCut c a (N+1) : ℤ)+1) ≤ 3 * bound l * (1+2*(missed as c a : ℤ)) := by
  have hc : c < N+1 := mem_range.mp (h.vertices.mem_iff.mp (mem_cons_self ..))
  let t := fromCut c a (N+1)
  have hh : t ≤ a ∧ a+t ≤ N+1 ∧ 2*t ≤ N := by unfold t fromCut; split <;> omega
  have hw : inner a t c = 0 := by unfold inner ramp t fromCut rev; split <;> omega
  have hx := inner_mass hh.1 hh.2.1
  rw [← h.vertex_mass hw] at hx
  have hy := short_mass hh.2.2
  rw [← mass_perm h.edges] at hy
  exact measure hl len _ _ (same a) hw hx hy (by intros; unfold short ramp; omega)
    (by intros; unfold short ramp; omega) (fun _ _ he => inner_edge he)

theorem basic (h : Labeled as c N) (ha : a ≤ N) (hl : 1 ≤ l)
    (len : ∀ xs ∈ as, xs.length ≤ l) :
    (pairs as : ℤ) + 1 ≤ (1 + 3 * bound l) * (1 + (missed as c a : ℤ)) := by
  have h₁ := exterior h hl len
  have h₂ := interior h ha hl len
  have h₃ : (pairs as : ℤ) ≤ (min c (N-c) : ℕ) + (fromCut c a (N+1) : ℤ) +
      (missed as c a : ℤ) := by have := reach h ha; omega
  nlinarith only [h₁,h₂,h₃]

end Cut.Spider

#print axioms Cut.Spider.basic
