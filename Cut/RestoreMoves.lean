import Cut.RestoreState

/-! Free attachments at zero, pairs, three-edge paths and the two reserved halvings. -/

namespace Cut.Restore.Signed
open Finset

def singletonEdge (p : Anchor) (s : ℤ) : List Edge := [⟨p,s⟩]
def pair (p : Anchor) (s : ℤ) : List Edge := [⟨p,s⟩, ⟨p,p.x - s⟩]
def path (p : Anchor) (s : ℤ) : List Edge :=
  [⟨p,s⟩, ⟨placed s,p.x - s⟩, ⟨placed (p.x - s),p.x - 2*s⟩]

variable {L B : List Edge} {P F : Finset ℤ} {n I : ℕ} {p : Anchor} {x y : ℤ}

private theorem singleton_ok (hp : Anchor.valid I p) (e : mag (p.x - x) = mag x) :
    Block (singletonEdge p x) I := by
  constructor
  · simpa [singletonEdge] using hp
  · simp [singletonEdge, Edge.depth, Edge.dist, e]

private theorem pair_ok (hp : Anchor.valid I p) (s : ℤ) : Block (pair p s) I := by
  constructor
  · simpa [pair] using hp
  · simpa [pair, Edge.depth, Edge.dist] using (List.Perm.swap (mag (p.x - s)) (mag s) [])

theorem path_ok (hp : Anchor.valid I p) (s : ℤ) : Block (path p s) I := by
  constructor
  · simp [path, Anchor.valid, placed] at hp ⊢
    exact hp
  · have h₁ : mag (s - (p.x - s)) = mag (p.x - 2*s) := by unfold mag; omega
    have h₂ : p.x - s - (p.x - 2*s) = s := by omega
    simp only [path, Edge.depth, Edge.dist, List.map_cons, List.map_nil, placed, h₁, h₂]
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

/-- The extra end is used only in the simultaneous selection argument. -/
private theorem partner (pos : 0 < I) (ne : x ≠ 0) (limit : mag x ≤ ceiling n I) :
    ∃ y, Ends x y n I := by
  by_cases h : x = 1
  · refine ⟨2, ne, by decide, by omega, limit, ?_, Or.inr ?_⟩
    · unfold mag ceiling; omega
    · unfold mag; omega
  · refine ⟨1, ne, by decide, h, limit, ?_, Or.inr ?_⟩
    · unfold mag ceiling; omega
    · unfold mag; omega

theorem Good.zero (g : Good L P F n I) (bound : L.length ≤ n) (hf : F.card ≤ I)
    (pos : 0 < I) (zero : p.x = 0) :
    ∃ s, (4 : ℤ) ∣ s ∧ Extension L (singletonEdge p s) P F n I := by
  obtain ⟨q,h⟩ := partner (x := 1) (n := n) pos (by decide) (by unfold mag ceiling; omega)
  apply g.extend bound hf h [(0,1)] (by simp) _ (singletonEdge p)
  · intro s
    exact singleton_ok (Or.inl (by rw [zero]; unfold mag; omega)) (by rw [zero]; unfold mag; omega)
  · simp [singletonEdge, eval]
  · simp [mem_family]

theorem Good.add_pair (g : Good L P F n I) (bound : L.length ≤ n) (hf : F.card ≤ I)
    (pos : 0 < I) (hp : Anchor.valid I p) (ne : p.x ≠ 0) (limit : mag p.x ≤ ceiling n I) :
    ∃ s, (4 : ℤ) ∣ s ∧ Extension L (pair p s) P F n I := by
  obtain ⟨q,h⟩ := partner pos ne limit
  apply g.extend bound hf h [(0,1),(p.x,-1)] (by simp) _ (pair p) (pair_ok hp)
  · simp [pair, eval, sub_eq_add_neg]
  · simp [mem_family]

theorem Good.add_path (g : Good L P F n I) (bound : L.length ≤ n) (hf : F.card ≤ I)
    (pos : 0 < I) (hp : Anchor.valid I p) (ne : p.x ≠ 0) (limit : mag p.x ≤ ceiling n I) :
    ∃ s, (4 : ℤ) ∣ s ∧ Extension L (path p s) P F n I := by
  obtain ⟨q,h⟩ := partner pos ne limit
  apply g.extend bound hf h [(0,1),(p.x,-1),(p.x,-2)] (by simp) _ (path p) (path_ok hp)
  · simp [path, eval, sub_eq_add_neg]
  · simp [mem_family]

def ticket (L : List Edge) (P : Finset ℤ) (x : ℤ) := potential P x ∧ unused L x

theorem Extension.reserve (g : Good L P F n I) (h : Extension L B P F n I) (hx : x ∈ B.map Edge.dst)
    (half : 2 * y = x ∨ 4 * y = x) :
    ticket (L ++ B) (P ∪ (B.map Edge.dst).toFinset) y := by
  let R := (B.map Edge.dst).toFinset
  have hr : x ∈ R := List.mem_toFinset.mpr hx
  obtain ⟨k, hk, ne, e⟩ : ∃ k ∈ factors, k ≠ 4 ∧ k * mag x = 4 * mag y := by
    rcases half with h | h
    · exact ⟨2, by decide, by decide, by unfold mag; omega⟩
    · exact ⟨1, by decide, by decide, by unfold mag; omega⟩
  have mark : 4 * mag y ∈ marks R := e ▸ member_mark hr hk
  refine ⟨marks_mono subset_union_right mark, ?_⟩
  unfold unused
  rw [List.map_append, List.mem_append]
  rintro (a | b)
  · obtain ⟨f, hf, he⟩ := List.mem_map.mp a
    change mag f.dst = mag y at he
    have h₀ := g.reserved f hf
    unfold potential at h₀
    rw [he] at h₀
    exact disjoint_left.mp h.disjoint h₀ mark
  · obtain ⟨f, hf, he⟩ := List.mem_map.mp b
    change mag f.dst = mag y at he
    have hf' : f.dst ∈ R := List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)
    exact ne (h.result.clean.separate x (mem_union_right _ hr) _ (mem_union_right _ hf')
      _ hk 4 (by decide) (by rw [e,he])).2

theorem Good.half (g : Good L P F n I) (t : ticket L P y) (half : 2 * y = x) :
    Good (L ++ singletonEdge (placed x) y) P F n I := by
  have h : Block (singletonEdge (placed x) y) I :=
    singleton_ok (Or.inr rfl) (by simp only [placed,mag]; omega)
  refine ⟨g.toBlock.join h, g.clean, g.budget.trans (by simp), ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨g.unique, by simp [singletonEdge], ?_⟩
    intro a ha b hb eq
    simp [singletonEdge, Edge.depth] at hb
    exact t.2 ((eq.trans hb) ▸ ha)
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact g.reserved _ h
    · simp [singletonEdge] at h
      exact h.symm ▸ t.1

#print axioms Good.zero
#print axioms Good.add_pair
#print axioms Good.add_path
#print axioms Extension.reserve
#print axioms Good.half

end Cut.Restore.Signed
