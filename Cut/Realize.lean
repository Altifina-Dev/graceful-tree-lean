import Cut.MakeSpider
import Cut.Uniform

/-! The estimates apply to actual spiders for every admissible pair (N,f). -/
namespace Cut.Spider
open List

theorem chunks {V : Type*} (m f r : ℕ) (xs : List V) (hr : r ≤ f)
    (hl : xs.length = f*m+r) :
    ∃ as : List (List V), as.length = f ∧ as.flatten = xs ∧
      ∀ ys ∈ as, m ≤ ys.length ∧ ys.length ≤ m+1 := by
  induction f generalizing xs r with
  | zero =>
    have : xs = [] := by apply eq_nil_of_length_eq_zero; simpa [show r = 0 by omega] using hl
    exact ⟨[],rfl,this.symm,by simp⟩
  | succ f ih =>
    rw [Nat.succ_mul] at hl
    let l := if r = 0 then m else m+1
    have le : l ≤ xs.length := by unfold l; split <;> omega
    obtain ⟨as,hf,hx,he⟩ := ih (r-1) (xs.drop l) (by omega)
      (by rw [length_drop]; unfold l; split <;> omega)
    refine ⟨xs.take l :: as,by simp [hf],by simp [hx],?_⟩
    intro ys hy
    rcases mem_cons.mp hy with rfl | hy
    · rw [length_take,min_eq_left le]; unfold l; split <;> omega
    · exact he ys hy

/-- All edge and vertex inventories are part of the conclusion. -/
theorem exists_balanced (N f : ℕ) (hf : 3 ≤ f) (_hn : f ≤ N) :
    ∃ (G : SimpleGraph (Fin (N+1))) (_ : DecidableRel G.Adj),
      G.IsTree ∧ Model G f (N/f) := by
  classical
  have hv : (Finset.univ : Finset (Fin (N+1))).toList.length = N+1 := by simp
  obtain ⟨c,xs,he⟩ := exists_cons_of_ne_nil (show (Finset.univ : Finset (Fin (N+1))).toList ≠ []
    from fun h => by rw [h,length_nil] at hv; omega)
  rw [he,length_cons] at hv
  have hp : 0 < f := by omega
  have hdiv := Nat.mod_add_div N f
  obtain ⟨as,hl,hx,ha⟩ := chunks (N/f) f (N%f) xs (Nat.mod_lt _ hp).le (by omega)
  have hc : (c :: as.flatten).Perm Finset.univ.toList := Perm.of_eq (by rw [hx,he])
  exact ⟨make c as,inferInstance,make_model hc hl ha⟩

end Cut.Spider

#print axioms Cut.Spider.exists_balanced
