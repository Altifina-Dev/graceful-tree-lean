import Cut.MixMenuRates

/-!
For each desired mark, choose any one batch that contains it.
Its individual offer claims just that mark's resources. Thus even a
long list of mutually compatible marks has a uniform lower bound.
-/

namespace Cut.MixMenu

open Finset Pick
open scoped Classical
noncomputable section

theorem prob_mono {A : Type*} (p : Law A) {f g : A → Prop} (d : ∀ a, f a → g a) :
    prob p f ≤ prob p g := by
  apply p.avg_mono
  intro a _
  by_cases h : f a
  · simp [h,d _ h]
  rw [hit_false h]
  unfold hit
  split <;> norm_num

variable {X Y R : Type*} {n : ℕ} [DecidableEq R]

theorem Rates.le_one (c : Rates n) : c.θ ≤ 1 := by
  have b : (1 : ℝ) ≤ degree n := by exact_mod_cast Nat.succ_pos (n*(n+1))
  have a := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := n) b) (c.pos.le.trans c.order)
  exact (by simpa only [mul_one] using a.trans c.small)

namespace Book

variable (p : Book X Y R n) [Fintype X] (c : Rates n)

theorem force {k : ℕ} (t : Finset p.Atom) (s : t.card ≤ k)
    (compatible : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (p.asks i) (p.asks j))
    (q : ℝ) (low : 0 ≤ q) (cap : q ≤ 1) (h : ∀ i ∈ t, q ≤ p.price c i)
    (f : p.State c → Prop) (suff : ∀ x, (∀ a ∈ t, p.win c a x) → f x) :
    q^k ≤ prob (menus (p.laws c)) f := by
  refine le_trans ?_ (prob_mono _ suff)
  rw [p.chance c t compatible]
  apply le_trans (pow_le_pow_of_le_one low cap s)
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => low) h

theorem marks {k : ℕ} (t : Finset Y) (s : t.card ≤ k)
    (compatible : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (p.claim i) (p.claim j))
    (haveAll : ∀ i ∈ t, ∃ a, i ∈ p.goods a) :
    c.ψ^k ≤ prob (menus (p.laws c)) (fun x => ∀ y ∈ t, p.marked c y x) := by
  choose a ha using (fun i : ↥t => haveAll i.val i.property)
  let f (i : ↥t) := p.one (a i) ⟨i.val,ha i⟩
  have use (i) : p.asks (f i) = p.claim i.val := by simp [asks,f,one,issue]
  refine p.force c (t.attach.image f) (card_image_le.trans (by simpa using s)) ?_
    _ c.pos.le (c.order.trans c.le_one) (fun i _ => (p.prices c i).1) _ ?_
  · intro i hi j hj ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    rw [use,use]
    exact compatible _ u.property _ v.property (fun e => ne (congrArg f (Subtype.ext e)))
  intro x h y hy
  let i : ↥t := ⟨y,hy⟩
  exact ⟨f i,by simp [f,i,one,issue],h _ (mem_image_of_mem f (mem_attach _ i))⟩

#print axioms marks

end Book
end
end Cut.MixMenu
