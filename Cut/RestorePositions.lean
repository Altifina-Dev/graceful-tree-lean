import Cut.RestoreBridge
import Cut.RestoreFinish

/-! The two lists consumed by any signed restoration, in the original units. -/

namespace Cut.Restore.Signed
open Finset

def Edge.atLabel (a Q : ℤ) (e : Edge) := (placed e.dst).label a Q
def Edge.length (a Q : ℤ) (e : Edge) := mag (e.atLabel a Q - e.src.label a Q)

def depths (L : List Edge) := (L.map Edge.depth).toFinset

variable {L : List Edge} {P F : Finset ℤ} {n I : ℕ} {a Q : ℤ}

private theorem label_sides (a Q : ℤ) (e : Edge) :
    e.atLabel a Q - a = e.depth ∨ e.atLabel a Q - a = Q - e.depth := by
  simp only [Edge.atLabel, Anchor.label, placed, Edge.depth, decide_eq_true_eq, mag]
  split <;> omega

private theorem length_sides {e : Edge} (hp : Anchor.valid I e.src)
    (hx : (I : ℤ) < e.depth) (hq : e.dist < Q) (a : ℤ) :
    e.length a Q = e.dist ∨ e.length a Q = Q - e.dist := by
  have high : e.src.high = true → e.src.x ≤ I := by
    rcases hp with h | h
    · unfold mag at h; omega
    · have h' := congrArg Anchor.high h
      rw [Bool.eq_iff_iff] at h'
      simp only [placed, decide_eq_true_eq] at h'
      intro hh
      have := h'.mp hh
      omega
  have low : e.src.high = false → -(I : ℤ) ≤ e.src.x := by
    rcases hp with h | h
    · unfold mag at h; omega
    · have h' := congrArg Anchor.high h
      rw [Bool.eq_iff_iff] at h'
      simp only [placed, decide_eq_true_eq] at h'
      intro hh
      have ne : e.src.high ≠ true := by simp [hh]
      have hn := mt h'.mpr ne
      omega
  simp only [Edge.atLabel, Edge.length, Anchor.label, Edge.depth, Edge.dist, placed, mag,
    decide_eq_true_eq] at hx hq ⊢
  cases h : e.src.high
  · have := low h
    simp only [Bool.false_eq_true, if_false]
    split <;> omega
  · have := high h
    simp only [if_true]
    split <;> omega

private theorem choose_sides {d f : Edge → ℤ}
    (nd : (L.map d).Nodup)
    (pos : ∀ e ∈ L, f e = d e ∨ f e = Q - d e) :
    ∃ b : ℤ → Bool, ∀ e ∈ L, f e = point Q b (d e) := by
  classical
  let b (i : ℤ) := decide (∃ e ∈ L, d e = i ∧ f e = Q - i)
  refine ⟨b, ?_⟩
  intro e he
  unfold point
  by_cases h : b (d e) = true
  · rw [if_pos h]
    obtain ⟨e', he', eq, h'⟩ := of_decide_eq_true h
    exact (List.inj_on_of_nodup_map nd he' he eq) ▸ h'
  · rw [if_neg h]
    exact (pos e he).resolve_right (fun k => h (decide_eq_true ⟨e,he,rfl,k⟩))

private theorem realized {d f : Edge → ℤ} {u : ℤ → Bool}
    (eq : ∀ e ∈ L, f e = point Q u (d e)) (nd : (L.map d).Nodup)
    (low : ∀ x ∈ L.map d, 2 * x < Q) {T : Finset ℤ} (he : (L.map d).toFinset = T) :
    Set.BijOn f {e | e ∈ L} (point Q u '' (T : Set ℤ)) := by
  subst T
  have inj : Set.InjOn (point Q u) ↑(L.map d).toFinset := by
    intro x hx y hy h
    have := low x (List.mem_toFinset.mp hx)
    have := low y (List.mem_toFinset.mp hy)
    unfold point at h
    split_ifs at h <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact ⟨d e, List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩), (eq e he).symm⟩
  · intro e he e' he' h
    rw [eq e he, eq e' he'] at h
    exact List.inj_on_of_nodup_map nd he he' (inj
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e', he', rfl⟩)) h)
  · rintro y ⟨i, hi, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact ⟨e, he, eq e he⟩

structure Taken (L : List Edge) (a Q : ℤ) (u v : ℤ → Bool) : Prop where
  labels : Set.BijOn (fun e => e.atLabel a Q - a) {e | e ∈ L} (point Q u '' (depths L : Set ℤ))
  lengths : Set.BijOn (Edge.length a Q) {e | e ∈ L} (point Q v '' (depths L : Set ℤ))

theorem Good.positions (g : Good L P F n I) (a : ℤ) (upper : 2 * ceiling n I < Q) :
    (depths L).card = L.length ∧ depths L ⊆ Icc (I : ℤ) (ceiling n I) ∧
      Disjoint F (depths L) ∧ ∃ u v, Taken L a Q u v := by
  have safe (x : ℤ) (hx : x ∈ L.map Edge.depth) :
      (I : ℤ) < x ∧ x ≤ ceiling n I ∧ x ∉ F := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact g.clean.depth (g.reserved e he)
  have low (x : ℤ) (hx : x ∈ L.map Edge.depth) : 2*x < Q := by have := safe x hx; omega
  have low' (x : ℤ) (hx : x ∈ L.map Edge.dist) : 2*x < Q :=
    low x (g.exchange.mem_iff.mpr hx)
  have nd := g.exchange.nodup g.unique
  have len (e : Edge) (he : e ∈ L) :
      e.length a Q = e.dist ∨ e.length a Q = Q - e.dist := by
    have h := safe e.dist (g.exchange.mem_iff.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
    exact length_sides (g.source _ he) (g.clean.depth (g.reserved _ he)).1 (by omega) _
  obtain ⟨u, hu⟩ := choose_sides (f := fun e => e.atLabel a Q - a) g.unique
    (fun e _ => label_sides a Q e)
  obtain ⟨v, hv⟩ := choose_sides nd len
  refine ⟨?_, ?_, ?_, u, v, realized hu g.unique low rfl, realized hv nd low' ?_⟩
  · rw [depths, List.toFinset_card_of_nodup g.unique, List.length_map]
  · intro x hx
    have := safe x (List.mem_toFinset.mp hx)
    exact mem_Icc.mpr (by omega)
  · exact disjoint_left.mpr fun x hx hx' => (safe x (List.mem_toFinset.mp hx')).2.2 hx
  · ext x
    simp only [depths, List.mem_toFinset]
    exact g.exchange.mem_iff.symm

#print axioms Good.positions

end Cut.Restore.Signed
