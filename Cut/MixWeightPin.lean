import Cut.MixWeightSections

/-! A fixed number specifies either one coordinate or an absolute
difference with a known offset. Once the other coordinates have
been assigned this leaves at most two choices. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

inductive Pin (I : Type*)
  | single (i : I) (v : ℤ)
  | gap (i j : I) (off v : ℤ) (ne : i ≠ j)

namespace Pin
variable {I : Type*} [DecidableEq I]

def scope : Pin I → Finset I
  | .single i _ => {i}
  | .gap i j _ _ _ => {i,j}

def Holds (z : I → ℤ) : Pin I → Prop
  | .single i v => z i = v
  | .gap i j off v _ => |z i-z j+off| = v

def options (k : I) (f : I → ℤ) : Pin I → Finset ℤ
  | .single _ v => {v}
  | .gap i j off v _ =>
    let base := if k = i then f j-off else f i+off
    {base+v,base-v}

theorem nonempty (p : Pin I) : p.scope.Nonempty := by
  cases p <;> simp [scope]

theorem limit (p : Pin I) (k : I) (f : I → ℤ) : (p.options k f).card ≤ 2 := by
  cases p with
  | single i v => simp [options]
  | gap i j off v ne =>
    simp only [options]
    exact (card_insert_le _ _).trans_eq (by simp)

theorem choices (p : Pin I) {k : I} (a : k ∈ p.scope)
    {t : Finset I} (other : p.scope.erase k ⊆ t) {f : I → ℤ} (h : p.Holds f) :
    f k ∈ p.options k (Codes.project t f) := by
  cases p with
  | single i v =>
    have e : k = i := mem_singleton.mp a
    subst k
    exact mem_singleton.mpr h
  | gap i j off v ne =>
    simp only [Holds,abs_eq_max_neg] at h
    simp only [scope,mem_insert,mem_singleton] at a
    rcases a with rfl|rfl
    · have b : j ∈ t := other (mem_erase.mpr ⟨Ne.symm ne,by simp [scope]⟩)
      simp only [options,if_true,Codes.project,if_pos b,mem_insert,mem_singleton]
      omega
    · have b : i ∈ t := other (mem_erase.mpr ⟨ne,by simp [scope]⟩)
      simp only [options,if_neg (Ne.symm ne),Codes.project,if_pos b,mem_insert,mem_singleton]
      omega

theorem solve (p : Pin I) (s : Finset (I → ℤ)) (t : Finset I)
    {k : I} (a : k ∈ p.scope) (incl : p.scope ⊆ t) (all : ∀ f ∈ s, p.Holds f) :
    (Codes.records s t).card ≤ (Codes.records s (t.erase k)).card * 2 := by
  have b : p.scope.erase k ⊆ t.erase k :=
    fun i hi => mem_erase.mpr
      ⟨(mem_erase.mp hi).1,incl (mem_erase.mp hi).2⟩
  have h := Codes.extend s (t.erase k) k (fun f => p.options k f)
    (p.limit k) (fun f hf => p.choices a b (all f hf))
  rwa [insert_erase (incl a)] at h

theorem count_pair (p q : Pin I) (s : Finset (I → ℤ)) (t : Finset I) (range : Finset ℤ)
    (a : p.scope ⊆ t) (b : q.scope ⊆ t) (ne : p.scope ≠ q.scope)
    (u : ∀ f ∈ s, p.Holds f) (v : ∀ f ∈ s, q.Holds f)
    (bound : ∀ f ∈ s, ∀ i ∈ t, f i ∈ range) :
    (Codes.records s t).card ≤ 4 * range.card^(t.card-2) := by
  have step (p q : Pin I) (a : p.scope ⊆ t) (b : q.scope ⊆ t) (n : ¬ p.scope ⊆ q.scope)
      (u : ∀ f ∈ s, p.Holds f) (v : ∀ f ∈ s, q.Holds f) :
      (Codes.records s t).card ≤ 4 * range.card^(t.card-2) := by
    obtain ⟨i,hi,h⟩ := not_subset.mp n
    obtain ⟨j,hj⟩ := q.nonempty
    have sb : q.scope ⊆ t.erase i := fun x hx =>
      mem_erase.mpr ⟨fun e => h (e ▸ hx),b hx⟩
    have k := Codes.unconstrained s ((t.erase i).erase j) range (fun f hf x hx =>
      bound _ hf _ (mem_erase.mp (mem_erase.mp hx).2).2)
    rw [card_erase_of_mem (sb hj),card_erase_of_mem (a hi),Nat.sub_sub] at k
    exact (p.solve s t hi a u).trans
      ((Nat.mul_le_mul_right _ ((q.solve s (t.erase i) hj sb v).trans
        (Nat.mul_le_mul_right _ k))).trans_eq (by ring))
  by_cases n : p.scope ⊆ q.scope
  · exact step q p b a (fun h => ne (Subset.antisymm n h)) v u
  exact step p q a b n u v

#print axioms count_pair
end Pin

end Cut.MixWeight
