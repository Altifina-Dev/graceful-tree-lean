import Cut.MixSupplyUpstream

/-!
Choose the parity of the start after the branch positions have
been found. Deleting the first possible position ensures that a
shift still leaves strictly positive indices.
-/

namespace Cut.MixSupply.Tree
open Finset
open scoped Classical

variable {T : Tree} {B D L : ℕ} {x : T.V}

def Early (T : Tree) (B L : ℕ) (x : T.V) :=
  ∃ J : Finset ℕ, B ≤ J.card ∧
    ∀ j ∈ J, 0 < j ∧ j%2 = 0 ∧ 20*j < L ∧ 3 ≤ T.G.degree (T.up x j)

theorem Upstream.early (h : T.Upstream (2*B+1) D x) (wide : 20*D < L) :
    ∃ d : ℕ, d ≤ 1 ∧ T.Early B L (T.up x d) := by
  obtain ⟨J,many,good⟩ := h
  let A := J.erase 1
  let E := A.filter (fun j => j%2 = 0)
  let O := A.filter (fun j => j%2 ≠ 0)
  have size : 2*B ≤ E.card + O.card := by
    have sub : A ⊆ E ∪ O := by
      intro j hj
      by_cases e : j%2 = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,e⟩)
    have cmp := (card_le_card sub).trans (card_union_le _ _)
    have drop : J.card ≤ A.card+1 := by
      apply le_trans _ (card_insert_le 1 A)
      apply card_le_card
      intro j hj
      by_cases e : j = 1
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e,hj⟩))
    omega
  by_cases plenty : B ≤ E.card
  · refine ⟨0,by decide,E,plenty,?_⟩
    intro j hj
    obtain ⟨m,e⟩ := mem_filter.mp hj
    obtain ⟨pos,upper,branch⟩ := good j (mem_erase.mp m).2
    exact ⟨pos,e,by omega,branch⟩
  let f (j : ℕ) := j-1
  have large (j : ℕ) (hj : j ∈ O) : 1 < j := by
    obtain ⟨ne,m⟩ := mem_erase.mp (mem_filter.mp hj).1
    have := (good _ m).1
    omega
  have inj : Set.InjOn f (O : Set ℕ) := by
    intro i hi j hj eq
    have := large _ hi
    have := large _ hj
    unfold f at eq
    omega
  refine ⟨1,le_rfl,O.image f,by rw [card_image_of_injOn inj]; omega,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := large j hj
  obtain ⟨m,odd⟩ := mem_filter.mp hj
  obtain ⟨_,upper,branch⟩ := good j (mem_erase.mp m).2
  unfold f
  rw [T.up_add,show 1+(j-1) = j by omega]
  exact ⟨by omega,by omega,by omega,branch⟩

structure Route (T : Tree) (H : Finset T.V) (B L D : ℕ) (x : T.V) : Prop where
  early : T.Early B L x
  clear : ∀ i ≤ 2*L, T.Clear H D 4 (T.up x i)
  next : ∀ i < 2*L, T.G.Adj (T.up x i) (T.up x (i+1))
  distinct : ∀ i ≤ 2*L, ∀ j ≤ 2*L, T.up x i = T.up x j → i = j

theorem route {H : Finset T.V} {d : ℕ} (root : T.R.root ∈ H)
    (clear : T.Clear H D (4*L+12) x) (le : d ≤ 1) (early : T.Early B L (T.up x d)) :
    T.Route H B L D (T.up x d) := by
  let v (i : ℕ) := T.up (T.up x d) i
  have clean (i : ℕ) (hi : i ≤ 2*L) : T.Clear H D 4 (v i) := by
    unfold v
    rw [T.up_add]
    exact clear.near (T.up_reach _ _) (by omega)
  have nonroot (i : ℕ) (hi : i ≤ 2*L) : v i ≠ T.R.root :=
    fun e => (clean i hi).here.1 (e.symm ▸ root)
  have strict (j : ℕ) (hj : j ≤ 2*L) (i : ℕ) (hi : i < j) :
      T.R.depth (v j) < T.R.depth (v i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have lower : T.R.depth (v (j+1)) < T.R.depth (v j) := by
        unfold v
        rw [T.up_succ]
        exact T.R.fall _ (nonroot j (by omega))
      by_cases e : i = j
      · rw [e]
        exact lower
      exact lower.trans (ih (by omega) (by omega))
  refine ⟨early,clean,?_,?_⟩
  · intro i hi
    rw [T.up_succ]
    exact T.based.adj (nonroot _ hi.le)
  intro i hi j hj eq
  have dep : T.R.depth (v i) = T.R.depth (v j) := congrArg T.R.depth eq
  rcases lt_trichotomy i j with l|e|g
  · exact ((strict j hj i l).ne dep.symm).elim
  · exact e
  exact ((strict i hi j g).ne dep).elim

#print axioms Upstream.early
#print axioms route

end Cut.MixSupply.Tree
