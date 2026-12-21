import Cut.Spider
import Cut.Invariant

/-! Interpreting the finite spider inequality on the same unordered edges
and with the same cuts as the main theorem. -/

namespace Cut.Spider
open List G57

variable {V : Type*}

def steps (c : V) : List V → List (V × V)
  | [] => []
  | v :: vs => (c,v) :: steps v vs

def paths (c : V) (as : List (List V)) := as.flatMap (steps c)

def unordered (e : V × V) := s(e.1,e.2)

def lab (g : V → ℕ) (e : V × V) : Pair := (g e.1,g e.2)

theorem read_path (g : V → ℕ) (c : V) (xs : List V) :
    chain (g c) (xs.map g) = (steps c xs).map (lab g) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [map_cons,chain,steps,map_cons,ih]; rfl

theorem read_arms (g : V → ℕ) (c : V) (as : List (List V)) :
    links (g c) (as.map (map g)) = (paths c as).map (lab g) := by
  induction as with
  | nil => rfl
  | cons xs as ih =>
    rw [map_cons,links,flatMap_cons,read_path,paths,flatMap_cons,map_append]
    exact congrArg (_ ++ ·) ih

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A decomposition of G into f arms of sizes m and m+1, counting the
center once. The two permutations express exactly the coverage of the
vertices and unordered edges. -/
def Model (G : SimpleGraph V) [DecidableRel G.Adj] (f m : ℕ) :=
  ∃ (c : V) (as : List (List V)), as.length = f ∧
    (∀ xs ∈ as, m ≤ xs.length ∧ xs.length ≤ m+1) ∧
    (c :: as.flatten).Perm Finset.univ.toList ∧
    ((paths c as).map unordered).Perm G.edgeFinset.toList

def value (g : Label V) (v : V) : ℕ := (g v).val

theorem labels (g : Label V) :
    (Finset.univ.toList.map (value g)).Perm (range (Fintype.card V)) := by
  apply (perm_ext_iff_of_nodup (Finset.univ.nodup_toList.map
    (show Function.Injective (value g) from fun _ _ he => g.injective (Fin.ext he)))
    nodup_range).mpr
  intro i
  rw [mem_map,mem_range]
  constructor
  · rintro ⟨v, _, rfl⟩
    exact (g v).isLt
  · intro hi
    exact ⟨g.symm ⟨i,hi⟩,by simp,by simp [value]⟩

theorem differences {g : Label V} (ht : G.IsTree) (hg : Realizes G g) :
    (G.edgeFinset.toList.map (edgeLength g)).Perm (colors (Fintype.card V - 1)) := by
  classical
  have hd : (G.edgeFinset.toList.map (edgeLength g)).Nodup := by
    refine G.edgeFinset.nodup_toList.map_on ?_
    intro e he e' he' h
    have H := (realizes_iff G ht g).mp hg
    exact congrArg Subtype.val
      (H (a₁ := ⟨e,SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he)⟩)
        (a₂ := ⟨e',SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he')⟩) h)
  apply (perm_ext_iff_of_nodup hd (nodup_range.map Nat.succ_injective)).mpr
  intro i
  obtain ⟨d,h⟩ := hg
  have hv (e : G.edgeSet) : edgeLength g e.val = (d e).val + 1 := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y => exact h x y (G.mem_edgeSet.mp he)
  rw [mem_map,mem_map]
  constructor
  · rintro ⟨e,he,rfl⟩
    let x : G.edgeSet := ⟨e,SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he)⟩
    exact ⟨_,mem_range.mpr (d x).isLt,(hv x).symm⟩
  · rintro ⟨i,hi,rfl⟩
    let x := d.symm ⟨i,mem_range.mp hi⟩
    exact ⟨x.val, Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr x.property),
      by rw [hv x]; simp [x]⟩

theorem crossing (g : Label V) (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ)
    (ys : List (V × V)) (hs : (ys.map unordered).Perm G.edgeFinset.toList) :
    ((ys.map (lab (value g))).filter (same (j+1))).length = misses G g j := by
  classical
  let b := fun e => decide (sameSide g j e)
  have he : b ∘ unordered = same (j+1) ∘ lab (value g) := by
    funext y
    rcases y with ⟨x,y⟩
    change decide (sameSide g j s(x,y)) =
      decide ((g x).val < j+1 ↔ (g y).val < j+1)
    simp only [sameSide_mk,Nat.lt_succ_iff]
  have h := (hs.filter b).length_eq
  rw [filter_map,he,length_map] at h
  rw [filter_map,length_map,h]
  unfold misses
  have hd := G.edgeFinset.nodup_toList.filter b
  rw [← toFinset_card_of_nodup hd]
  congr 1
  ext e
  simp [b]

theorem model_bound {f m : ℕ} (ht : G.IsTree) (tree : Model G f m)
    (hm : 1 ≤ m) {r : ℕ} (hr : Attains G r) :
    let N := Fintype.card V - 1
    min (f^2) (N*(N-f)) ≤ 7*N*(1+r) := by
  obtain ⟨c,as,hf,hb,hv,he⟩ := tree
  obtain ⟨g,j,hg,hj,rfl⟩ := hr
  let bs := as.map (map (value g))
  have hl : Labeled bs (value g c) (Fintype.card V - 1) := by
    constructor
    · have h := (hv.map (value g)).trans (labels g)
      rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega]
      simpa only [bs,map_flatten,map_cons] using h
    · rw [show bs = as.map (map (value g)) from rfl, read_arms,map_map]
      have h := (he.map (edgeLength g)).trans (differences ht hg)
      rw [map_map] at h
      exact h
  have bal : Balanced bs m := by
    intro xs hx
    obtain ⟨ys,hy,rfl⟩ := mem_map.mp hx
    rw [length_map]
    exact hb ys hy
  have h := finite_bound hl (a := j+1) (by omega) hm bal
  unfold missed bs at h
  rw [length_map,hf,read_arms,crossing g G j _ he] at h
  exact h

/-- The uniform lower bound, clearing the denominators 7 and N. This also
covers a spider for which sigma is infinite. -/
theorem sigma_bound {f m : ℕ} (ht : G.IsTree) (tree : Model G f m)
    (hm : 1 ≤ m) (hn : 2 ≤ Fintype.card V) :
    let N := Fintype.card V - 1
    (↑(min (f^2) (N*(N-f))) : ℕ∞) ≤ (↑(7*N) : ℕ∞)*(1+sigma G) := by
  classical
  intro N
  unfold sigma
  split
  next h =>
    have H := model_bound ht tree hm (Nat.find_spec h)
    rw [← ENat.coe_one, ← ENat.coe_add, ← ENat.coe_mul, ENat.coe_le_coe]
    exact H
  next =>
    have hn' : 0 < N := by unfold N; omega
    have hh : (↑(7*N) : ℕ∞) ≠ 0 := by
      exact fun he => (show 7*N ≠ 0 by omega) (ENat.coe_inj.mp he)
    rw [show (1:ℕ∞) + ⊤ = ⊤ by simp, ENat.mul_top hh]
    exact le_top

end Cut.Spider

#print axioms Cut.Spider.model_bound
#print axioms Cut.Spider.sigma_bound
