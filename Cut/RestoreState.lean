import Cut.RestoreBatch

/-!
The state records one directed edge per restored vertex. Shortened edges
are handled separately, since their length has already been paid for.
-/

namespace Cut.Restore.Signed
open Finset

structure Anchor where
  x : ℤ
  high : Bool

def placed (x : ℤ) : Anchor := ⟨x, decide (x < 0)⟩

def Anchor.valid (I : ℕ) (p : Anchor) := mag p.x ≤ I ∨ p = placed p.x

structure Edge where
  src : Anchor
  dst : ℤ

def Edge.depth (e : Edge) := mag e.dst
def Edge.dist (e : Edge) := mag (e.src.x - e.dst)

structure Block (L : List Edge) (I : ℕ) : Prop where
  source : ∀ e ∈ L, Anchor.valid I e.src
  exchange : (L.map Edge.depth).Perm (L.map Edge.dist)

structure Good (L : List Edge) (P F : Finset ℤ) (n I : ℕ) : Prop extends Block L I where
  clean : Clean P F n I
  budget : P.card ≤ L.length
  unique : (L.map Edge.depth).Nodup
  reserved : ∀ e ∈ L, potential P e.dst

variable {L B : List Edge} {P F R : Finset ℤ} {n I : ℕ} {p q s : ℤ}

theorem Good.start (F : Finset ℤ) (n I : ℕ) : Good [] ∅ F n I :=
  ⟨⟨by simp, by simp⟩, clean_empty _ _ _, by simp, by simp, by simp⟩

theorem Block.join (a : Block L I) (b : Block B I) : Block (L ++ B) I := by
  refine ⟨fun e he => (List.mem_append.mp he).elim (a.source e) (b.source e), ?_⟩
  rw [List.map_append, List.map_append]
  exact a.exchange.append b.exchange

theorem marks_mono (sub : P ⊆ R) : marks P ⊆ marks R := by
  apply image_mono
  intro t ht
  obtain ⟨h, k⟩ := mem_product.mp ht
  exact mem_product.mpr ⟨sub h, k⟩

theorem potential_of_mem {x : ℤ} (h : x ∈ P) : potential P x := member_mark h (by decide)

theorem Clean.inj (c : Clean P F n I) : Set.InjOn mag ↑P := by
  intro x hx y hy eq
  exact (c.separate x hx y hy 1 (by decide) 1 (by decide) (by rw [eq])).1

theorem Good.append (g : Good L P F n I) (b : Block B I)
    (fresh : (B.map Edge.dst).Nodup)
    (clean : Clean (P ∪ (B.map Edge.dst).toFinset) F n I)
    (dis : Disjoint (marks P) (marks (B.map Edge.dst).toFinset)) :
    Good (L ++ B) (P ∪ (B.map Edge.dst).toFinset) F n I := by
  refine ⟨g.toBlock.join b, clean, ?_, ?_, ?_⟩
  · apply (card_union_le _ _).trans
    rw [List.toFinset_card_of_nodup fresh, List.length_map, List.length_append]
    exact Nat.add_le_add_right g.budget _
  · rw [List.map_append, List.nodup_append]
    refine ⟨g.unique, ?_, ?_⟩
    · change (B.map (mag ∘ Edge.dst)).Nodup
      rw [← List.map_map]
      refine fresh.map_on ?_
      intro x hx y hy
      exact clean.inj (mem_union_right _ (List.mem_toFinset.mpr hx))
        (mem_union_right _ (List.mem_toFinset.mpr hy))
    · intro a ha b hb eq
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
      change mag e.dst = mag f.dst at eq
      have h := g.reserved e he
      unfold potential at h
      rw [eq] at h
      exact disjoint_left.mp dis h (potential_of_mem (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨f, hf, rfl⟩)))
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact marks_mono (subset_union_left) (g.reserved e he)
    · exact potential_of_mem (mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨e, he, rfl⟩)))

/-- Every free operation reserves all marks of its chosen coordinates.
In particular, no previously reserved depth can be consumed. -/
structure Extension (L B : List Edge) (P F : Finset ℤ) (n I : ℕ) : Prop where
  result : Good (L ++ B) (P ∪ (B.map Edge.dst).toFinset) F n I
  disjoint : Disjoint (marks P) (marks (B.map Edge.dst).toFinset)

def unused (L : List Edge) (x : ℤ) := mag x ∉ L.map Edge.depth

theorem Extension.keep (h : Extension L B P F n I) {x : ℤ} (hx : potential P x)
    (free : unused L x) : unused (L ++ B) x := by
  unfold unused at *
  rw [List.map_append, List.mem_append]
  rintro (a | b)
  · exact free a
  obtain ⟨e, he, eq⟩ := List.mem_map.mp b
  change mag e.dst = mag x at eq
  unfold potential at hx
  rw [← eq] at hx
  exact disjoint_left.mp h.disjoint hx (potential_of_mem (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨e, he, rfl⟩)))

theorem Good.extend (g : Good L P F n I) (bound : L.length ≤ n) (hf : F.card ≤ I)
    (H : Ends p q n I) (V : List Form) (distinct : V.Nodup)
    (sub : ∀ u ∈ V, u ∈ family p q)
    (children : ℤ → List Edge) (sound : ∀ s, Block (children s) I)
    (forms : ∀ s, (children s).map Edge.dst = V.map fun u => eval u s) :
    ∃ s, (4 : ℤ) ∣ s ∧ Extension L (children s) P F n I := by
  obtain ⟨s, hs, clean, dis, inj⟩ := add_batch H g.clean (g.budget.trans bound) hf
  have hsub : ((children s).map Edge.dst).toFinset ⊆ batch p q s := by
    rw [forms]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact mem_image.mpr ⟨u, sub u hu, rfl⟩
  have nodup : ((children s).map Edge.dst).Nodup := by
    rw [forms]
    exact distinct.map_on (fun u hu v hv => inj (sub u hu) (sub v hv))
  have hd := dis.mono_right (marks_mono hsub)
  exact ⟨s, hs, g.append (sound s) nodup (clean.subset (union_subset_union_right hsub)) hd, hd⟩

#print axioms Good.extend

end Cut.Restore.Signed
