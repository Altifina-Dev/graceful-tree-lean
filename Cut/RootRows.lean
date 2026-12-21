import Cut.RootGrow
import Cut.RootSlice

/-!
A table lists vertices together with proposed labels. It can be
constructed in any order. When all the vertices occur exactly once
it determines the labeling on the graph.
-/

namespace Cut.Root

open G57 List

abbrev Rows (V : Type*) := List (V × ℕ)

namespace Rows

variable {V : Type*} {us vs rs : Rows V} {f p : V → ℕ} {a : V} {x : ℕ}

def keys (rs : Rows V) := rs.map Prod.fst
def values (rs : Rows V) := rs.map Prod.snd
def fits (rs : Rows V) (f : V → ℕ) := ∀ z ∈ rs, f z.1 = z.2
def due (p : V → V) (f : V → ℕ) (z : V) := Nat.dist (f z) (f (p z))

theorem keys_append (xs ys : Rows V) : keys (xs ++ ys) = keys xs ++ keys ys := map_append
theorem values_append (xs ys : Rows V) : values (xs ++ ys) = values xs ++ values ys := map_append

theorem fits_cons : fits ((a,x)::rs) f ↔ f a = x ∧ fits rs f := forall_mem_cons
theorem fits_append : fits (us ++ vs) f ↔ fits us f ∧ fits vs f := forall_mem_append

theorem fits.read (h : fits rs f) : (keys rs).map f = values rs := by
  rw [keys,values,map_map]
  exact map_congr_left h

theorem exists_fit (h : (keys rs).Nodup) : ∃ f, fits rs f := by
  classical
  induction rs with
  | nil => exact ⟨fun _ => 0,by simp [fits]⟩
  | cons z rs ih =>
    obtain ⟨a,x⟩ := z
    obtain ⟨hna,hn⟩ := nodup_cons.mp h
    obtain ⟨f,hf⟩ := ih hn
    refine ⟨Function.update f a x,fits_cons.mpr ⟨Function.update_self ..,?_⟩⟩
    intro z hz
    have ne : z.1 ≠ a := fun e => hna (mem_map.mpr ⟨z,hz,e⟩)
    rw [Function.update_of_ne ne]
    exact hf z hz

theorem zip_keys {xs : List V} {ys : List ℕ} (h : ys.length = xs.length) :
    keys (xs.zip ys) = xs := by
  simp [keys,map_fst_zip,h]

theorem zip_values {xs : List V} {ys : List ℕ} (h : ys.length = xs.length) :
    values (xs.zip ys) = ys := by
  simp [values,map_snd_zip,h]

theorem finish [Fintype V] (R : Rooting V) (rs : Rows V)
    (all : (keys rs).Perm Finset.univ.toList) (nd : (values rs).Nodup)
    (low : (R.root,0) ∈ rs) (upper : ∀ i ∈ values rs, i ≤ Λ*Fintype.card V)
    (pay : ∀ f, fits rs f → ((keys rs).map (due R.parent f)).Perm (values rs)) :
    ∃ f, Realizes R f := by
  obtain ⟨f,h⟩ := exists_fit (all.symm.nodup (Finset.nodup_toList _))
  have mem (x : V) : x ∈ keys rs := all.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ _))
  refine ⟨f,?_,h _ low,?_,?_⟩
  · rw [← h.read] at nd
    exact fun x y => inj_on_of_nodup_map nd (mem x) (mem y)
  · intro x
    apply upper
    rw [← h.read]
    exact mem_map_of_mem (mem x)
  · have eq := pay f h
    rw [← h.read] at eq
    exact (all.symm.map _).trans (eq.trans (all.map _))

#print axioms finish

end Rows

end Cut.Root
