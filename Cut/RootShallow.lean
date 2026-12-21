import Cut.RootOutline

/-!
The one-parent theorem for trees with all vertices at distance
at most forty-two from the root.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*}

theorem fresh_singles (n : ℕ) (us : List ℕ) {s : ℕ} (size : us.length+n+1 ≤ 100*s) :
    ∃ ys, ys.length = n ∧ Fresh us ys ∧
      ∀ y ∈ ys, 2*(factor*s) < y ∧ y < 3*(factor*s) ∧ modulus ∣ y := by
  induction n generalizing us with
  | zero => exact ⟨[],rfl,⟨by simp,by simp⟩,by simp⟩
  | succ n ih =>
    obtain ⟨xs,hx,fr,hb⟩ := ih us (by omega)
    have h : ample (factor*s) (xs ++ us) :=
      ample_of_count (s := s) (by rw [length_append,hx]; omega) le_rfl
    obtain ⟨x,hi,hx',hd,hf⟩ := single _ h
    exact ⟨x :: xs,by simp [hx],fr.combine hf,forall_mem_cons.mpr ⟨⟨hi,hx',hd⟩,hb⟩⟩

theorem limit (s : ℕ) : Λ*s = 10000*(factor*s) := by
  rw [Λ,factor,Nat.mul_assoc]
  rfl

variable [Fintype V] (R : Rooting V)

theorem at_children {xs : List V} (h : Outline R xs) (root : ∀ x ∈ xs, R.parent x = R.root) :
    ∃ f, Realizes R f := by
  let s := Fintype.card V
  obtain ⟨a,ha⟩ := h.attach
  have count : xs.length + weight a xs + 1 = s := ha.account
  obtain ⟨ys,hy,fr,hb⟩ := fresh_singles xs.length [] (s := s) (by simp; omega)
  let rs := xs.zip ys
  have key : keys rs = xs := zip_keys hy
  have val : values rs = ys := zip_values hy
  have pending : Pending R.parent a rs ys s (Λ*s) := by
    intro z hz
    have hm : z.1 ∈ xs := key ▸ (show z.1 ∈ keys rs from mem_map_of_mem hz)
    have hv : z.2 ∈ ys := val ▸ (show z.2 ∈ values rs from mem_map_of_mem hz)
    obtain ⟨hl,hu,hd⟩ := hb _ hv
    have h₀ : Forest.threshold s 41 ≤ factor*s := Forest.threshold_full (by omega)
    have := ha.grow _ hm
    have hold := Hold.fresh hv (show 41 ≤ 64 by decide) (by omega) fr
    rw [append_nil] at hold
    exact ⟨this.1,this.2,by rw [limit]; omega,fr.unique,hv,hold,le_rfl,by omega,hd⟩
  have sep : (values rs).Pairwise Apart := val.symm ▸ fr.inside
  obtain ⟨extra,hx⟩ := expand fr.unique sep pending (by rw [hy,key]; omega)
  apply ha.finish (Perm.of_eq key) hx.toBeneath
  · rw [val,nodup_cons]
    refine ⟨?_,perm_append_comm.nodup hx.distinct⟩
    intro hz
    rcases mem_append.mp hz with e | e
    · have := hb _ e
      omega
    · exact (hx.range _ e).1.ne rfl
  · intro i hi
    rcases mem_append.mp hi with hi | hi
    · rw [val] at hi
      have := hb _ hi
      change i ≤ Λ*s
      rw [limit]
      omega
    · exact (hx.range _ hi).2
  · intro f hz hf
    rw [← hf.read,key]
    apply Perm.of_eq
    apply map_congr_left
    intro x h
    simp [due,root _ h,hz,Nat.dist]

variable [DecidableEq V]

noncomputable def children := (Finset.univ.filter (fun x => x ≠ R.root ∧ R.parent x = R.root)).toList

theorem mem_children {x : V} : x ∈ children R ↔ x ≠ R.root ∧ R.parent x = R.root := by
  simp [children]

theorem child_outline (short : short R (children R) 41) : Outline R (children R) := by
  refine ⟨Finset.nodup_toList _,by simp [mem_children],?_,short⟩
  exact fun _ h e => (mem_children R).mpr ⟨h,e⟩

theorem child_label (short : short R (children R) 41) : ∃ f, Realizes R f :=
  at_children R (child_outline R short) (fun _ hx => (mem_children R |>.mp hx).2)

omit [DecidableEq V] in
theorem shallow (low : ∀ x, R.parent^[42] x = R.root) : ∃ f, Realizes R f := by
  classical
  apply child_label R
  intro x
  refine ⟨41,le_rfl,?_⟩
  by_cases h : R.parent^[41] x = R.root
  · exact Or.inl h
  · exact Or.inr ((mem_children R).mpr ⟨h,by rw [← Function.iterate_succ_apply' R.parent 41 x]; exact low x⟩)

#print axioms shallow

end Cut.Root
