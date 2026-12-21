import Cut.RestoreBranch

/-!
Attach arbitrary prescribed branch programs at the vertices of a restored
path. All the path coordinates are chosen before the branch programs run.
-/

namespace Cut.Restore.Signed
open Finset

variable {L B C : List Edge} {P F : Finset ℤ} {n I k : ℕ} {p q u v : Anchor}

theorem Extension.empty (g : Good L P F n I) : Extension L [] P F n I := by
  exact ⟨by simpa using g, by simp [marks]⟩

private theorem marks_union (P R : Finset ℤ) : marks (P ∪ R) = marks P ∪ marks R := by
  ext w
  constructor
  · intro h
    obtain ⟨⟨x, k⟩, ht, rfl⟩ := mem_image.mp h
    obtain ⟨hx, hk⟩ := mem_product.mp ht
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (member_mark hx hk)
    · exact mem_union_right _ (member_mark hx hk)
  · exact fun h => (mem_union.mp h).elim (fun hl => marks_mono subset_union_left hl)
      (fun hr => marks_mono subset_union_right hr)

theorem Extension.join (h : Extension L B P F n I)
    (k : Extension (L ++ B) C (P ∪ (B.map Edge.dst).toFinset) F n I) :
    Extension L (B ++ C) P F n I := by
  constructor
  · rw [List.map_append, List.toFinset_append, ← List.append_assoc, ← union_assoc]
    exact k.result
  · rw [List.map_append, List.toFinset_append, marks_union, disjoint_union_right]
    exact ⟨h.disjoint, k.disjoint.mono_left (marks_mono subset_union_left)⟩

theorem Good.insert_path (g : Good L P F n I) (bound : L.length + 12*k ≤ n) (hf : F.card ≤ I)
    (m : Middle p q n I) :
    ∃ B u v, Chain k p q B u v ∧ Middle u v n I ∧ Extension L B P F n I := by
  induction k generalizing L P p q with
  | zero => exact ⟨[], p, q, .nil _ _, m, .empty g⟩
  | succ k ih =>
    obtain ⟨s, hs, ext⟩ := g.bridge (by omega) hf m
    have budget : (L ++ step p q s).length + 12*k ≤ n := by simp [step,path]; omega
    obtain ⟨B, u, v, h, ha, res⟩ := ih ext.result budget (m.advance ext)
    exact ⟨_, u, v, Chain.cons hs h, ha, ext.join res⟩

private theorem step_div {s : ℤ} (dl : (4 : ℤ) ∣ p.x) (dr : (4 : ℤ) ∣ q.x) (ds : (4 : ℤ) ∣ s) :
    ∀ x ∈ (step p q s).map Edge.dst, (4 : ℤ) ∣ x := by
  simp [step,path,placed]
  omega

theorem Chain.div (h : Chain k p q B u v) (dl : (4 : ℤ) ∣ p.x) (dr : (4 : ℤ) ∣ q.x) :
    ∀ x ∈ B.map Edge.dst, (4 : ℤ) ∣ x := by
  induction h with
  | nil => simp
  | cons ds rest ih =>
    intro x hx
    rw [List.map_append, List.mem_append] at hx
    exact hx.elim (step_div dl dr ds x)
      (ih (by simp only [next,placed]; omega) (by simp only [next,placed]; omega) x)

def weight (A : List (Forest .fresh)) := (A.map Forest.size).sum

inductive Attached : List (Forest .fresh) → List ℤ → List Edge → Prop
  | nil : Attached [] [] []
  | cons {a A x X B C} (h : Realized a (placed x) B) (k : Attached A X C) :
      Attached (a :: A) (x :: X) (B ++ C)

theorem Attached.size {A X} (h : Attached A X B) : B.length = weight A := by
  induction h with
  | nil => rfl
  | cons h k ih => rw [List.length_append, h.size, ih]; simp [weight]

private theorem attach (g : Good L P F n I) (pos : 0 < I) (hf : F.card ≤ I)
    (A : List (Forest .fresh)) (X : List ℤ)
    (eq : A.length = X.length) (nd : X.Nodup)
    (ready : ∀ x ∈ X, Ready .fresh (placed x) L P n I)
    (sep : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → ∀ y, Mode.fresh.needs (placed z) y →
      independent .fresh (placed x) y)
    (room : L.length + weight A ≤ n) :
    ∃ C R, Attached A X C ∧ Good (L ++ C) R F n I := by
  induction A generalizing X L P with
  | nil =>
    have : X = [] := by simpa using eq.symm
    subst X
    exact ⟨_, _, .nil, by simpa using g⟩
  | cons a A ih =>
    cases X with
    | nil => simp at eq
    | cons x X =>
      have h : x ∈ x :: X := List.mem_cons_self
      rw [List.nodup_cons] at nd
      have sub (z : ℤ) (hz : z ∈ X) := List.mem_cons_of_mem x hz
      have cost : weight (a :: A) = a.size + weight A := by simp [weight]
      rw [cost] at room
      obtain ⟨B,Y,r,g',k⟩ := a.possible pos hf g (ready x h) (by omega)
      have next (z : ℤ) (hz : z ∈ X) : Ready .fresh (placed z) (L ++ B) Y n I :=
        (ready z (sub z hz)).after k (sep _ h _ (sub z hz) (fun e => nd.1 (e.symm ▸ hz)))
      obtain ⟨C,R,s,g''⟩ := ih g' X (by simpa using eq) nd.2 next
        (fun i hi j hj => sep i (sub i hi) j (sub j hj)) (by rw [List.length_append,r.size]; omega)
      exact ⟨_, R, .cons r s, by rwa [← List.append_assoc]⟩

theorem Good.insert_decorated (g : Good L P F n I) (pos : 0 < I) (hf : F.card ≤ I)
    (m : Middle p q n I) (A : List (Forest .fresh)) (nodes : A.length = 12*k)
    (room : L.length + (12*k + weight A) ≤ n) :
    ∃ B C u v R, Chain k p q B u v ∧ Attached A (B.map Edge.dst) C ∧
      (∀ a Q, mag (u.label a Q - v.label a Q) = mag (p.label a Q - q.label a Q)) ∧
      Good (L ++ (B ++ C)) R F n I := by
  obtain ⟨B,u,v,h,m',e⟩ := g.insert_path (k := k) (by omega) hf m
  have div := h.div m.divL m.divR
  obtain ⟨C,R,s,g'⟩ := attach e.result pos hf A (B.map Edge.dst)
    (by rw [List.length_map,h.size,nodes]) e.distinct (fun x hx => e.ready g hx (div x hx))
    (fun _ hx _ hy ne _ => e.other hx hy ne) (by rw [List.length_append,h.size]; omega)
  exact ⟨_, C, _, _, R, h, s, h.length_preserved m m', by rwa [← List.append_assoc]⟩

#print axioms Good.insert_decorated

end Cut.Restore.Signed
