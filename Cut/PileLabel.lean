import Cut.PileAssemble
import Cut.PileRestore
import Cut.DoubleInterface

/-!
Count requests by the actual number of removed leaves at each
retained vertex. This allows either order of the two large parents.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {K : Finset V} {u v : K} {D P N : ℕ}

noncomputable def demand (T : SimpleGraph V) [DecidableRel T.Adj] (K : Finset V) (x : V) :=
  (pile T x \ K).card

namespace Prune
variable (b : Prune T R K)

def active (x : K) := ∃ y ∈ removed K, b.up y = x

theorem asks_count {f : K → ℕ} (inj : Function.Injective f) (x : K) :
    (b.asks f).count (f x) = demand T K x := by
  rw [asks,List.count_eq_length_filter,List.filter_map,
    List.length_map,demand]
  let xs := (removed K).filter (fun y => f (b.up y) == f x)
  have simple : xs.Nodup := (show (removed K).Nodup from nodup_toList _).filter _
  suffices e : xs.Perm (pile T x.val \ K).toList from
    e.length_eq.trans (length_toList _)
  apply (perm_ext_iff_of_nodup simple (nodup_toList _)).mpr
  intro y
  simp only [xs,List.mem_filter,mem_removed,beq_iff_eq,inj.eq_iff,mem_toList,mem_sdiff,
    b.toBased.in_pile]
  exact ⟨fun h => ⟨⟨b.leaf h.1, congrArg Subtype.val h.2⟩,h.1⟩,
    fun h => ⟨h.2,Subtype.ext h.1.2⟩⟩

theorem label (d : 1 ≤ D) (ev : Even P) (lo : P+D ≤ N) (hi : N ≤ P+D+1)
    (wide : 4*D < P) (size : Fintype.card V = N+1)
    (left : 21*D ≤ demand T K u) (right : 21*D ≤ demand T K v)
    (small : ∀ z : K, z ≠ u → z ≠ v → Even (demand T K z))
    (ok : Double.Restored b.core b.active u v D P) : Graceful T := by
  obtain ⟨f,extra,fu,fv,inj,pos,spare,nd,zone,old⟩ := ok
  have zero : 0 ∈ univ.toList.map f := List.mem_map.mpr ⟨u,by simp,fu⟩
  have sum : (b.asks f).length + (univ.toList.map f).length = N+1 := by
    simpa [asks] using (removed_size K).trans size
  have left' : 21*D ≤ (b.asks f).count 0 := by
    rw [← fu,b.asks_count inj]
    exact left
  have right' : 21*D ≤ (b.asks f).count P := by
    rw [← fv,b.asks_count inj]
    exact right
  have bounds : ∀ i ∈ b.asks f, i ≤ D ∨ (P ≤ i ∧ i ≤ P+D) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    exact pos (b.up y) ⟨y,hy,rfl⟩
  have pairs : ∀ i, i ≠ 0 → i ≠ P → Even ((b.asks f).count i) := by
    intro i i0 iP
    by_cases h : i ∈ b.asks f
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      rw [b.asks_count inj]
      exact small _ (fun h => i0 ((congrArg f h).trans fu)) (fun h => iP ((congrArg f h).trans fv))
    rw [count_eq_zero_of_not_mem h]
    exact ⟨0,rfl⟩
  obtain ⟨rs,hp,hx,hy⟩ := restore d ev lo hi wide nd zero zone old spare sum left' right' bounds pairs
  exact b.assemble f rs hp (by rw [size]; exact hx) (by rw [size]; exact hy)

end Prune
end Cut.Piles
