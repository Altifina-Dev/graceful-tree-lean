import Cut.MixMarkEditable

/-!
For any collection of lists for the closing procedure, monitor
one count per list. The number of tests is independent of the
sizes of the lists and of the size of the targeted edit.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {X I O : Type*}

def Uniform (d : ℕ) (s : Finset ((I → O) → ℝ)) := ∀ f ∈ s, Stable d f

theorem Uniform.union {s t : Finset ((I → O) → ℝ)} {d e : ℕ}
    (h : Uniform d s) (g : Uniform e t) : Uniform (max d e) (s ∪ t) := by
  intro f hf i x y a
  rcases mem_union.mp hf with v|v
  · exact (h f v i x y a).trans (Nat.cast_le.mpr (le_max_left _ _))
  exact (g f v i x y a).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem Tracks.union {s t : Finset (X → ℝ)} {u : Pick.Law X} {ε : ℝ} {x : X} :
    Tracks u (s ∪ t) ε x ↔ Tracks u s ε x ∧ Tracks u t ε x := by
  simp only [Tracks,forall_mem_union]

namespace Library

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r)) {J A : Type*}

def request (js : Finset J) (u : J → Finset A) (f : J → A → Finset Asset) :=
  js.image (fun j x => tally (u j) (f j) (p.pool.store.marked c x))

variable {js : Finset J} {u : J → Finset A} {f : J → A → Finset Asset} {d : ℕ}

theorem request_size : (p.request c js u f).card ≤ js.card := card_image_le

theorem request_stable (small : ∀ j ∈ js, ∀ z, Dict.load (u j) (f j) z ≤ d) :
    Uniform (influence (width r)*d) (p.request c js u f) := by
  intro F hF
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hF
  exact (p.marked_narrow c).stable (small j hj)

variable {ε : ℝ} {x : p.State c}

theorem request_pass (h : Tracks (Pick.menus (p.menu c)) (p.request c js u f) ε x)
    (size : ∀ j ∈ js, ∀ i ∈ u j, (f j i).card ≤ d)
    (fit : ∀ j ∈ js, ∀ i ∈ u j, Dict.Compatible (f j i) (claim path))
    (ok : ∀ j ∈ js, ∀ i ∈ u j, ∀ y ∈ f j i, y.Allowed path M ∧ Initial path y) :
    ∀ j ∈ js, c.ψ^d * (u j).card ≤
      (((u j).filter (fun i => f j i ⊆ p.pool.store.marked c x)).card:ℝ) + ε := by
  intro j hj
  have g := (abs_sub_le_iff.mp (h _ (mem_image_of_mem _ hj))).2
  have a := (p.mark_test c (size j hj) (fit j hj) (ok j hj)).trans (sub_le_iff_le_add'.mp g)
  rw [tally_eq] at a
  exact a

def readCounts (s : Finset (Finset Asset)) :=
  s.image (fun u x => tally u (fun a => {a}) (p.pool.store.marked c x))

theorem counts_stable (s : Finset (Finset Asset)) :
    Uniform (influence (width r)) (p.readCounts c s) := by
  intro F hF
  obtain ⟨u,_,rfl⟩ := mem_image.mp hF
  simpa only [mul_one] using (p.marked_narrow c).tally_stable (MixMark.once u)

theorem counts_pass {s : Finset (Finset Asset)}
    (h : Tracks (Pick.menus (p.menu c)) (p.readCounts c s) ε x) :
    ∀ u ∈ s, |((u ∩ p.pool.store.marked c x).card:ℝ) -
      ∑ a ∈ u, prob (Pick.menus (p.menu c)) (p.mark c a)| ≤ ε := by
  intro u hu
  have g := h _ (mem_image_of_mem _ hu)
  rw [tally_mean,tally_eq] at g
  have q (a : Asset) : (fun y => ({a} : Finset _) ⊆ p.pool.store.marked c y) =
      p.mark c a := by
    funext y
    exact propext (singleton_subset_iff.trans (p.pool.store.mem_marked c y))
  simp_rw [q] at g
  have eq : u.filter (fun a => ({a} : Finset _) ⊆ p.pool.store.marked c x) =
      u ∩ p.pool.store.marked c x := by ext; simp
  rwa [eq] at g

#print axioms request_pass
#print axioms counts_pass

end Library
end
end Cut.MixMark
