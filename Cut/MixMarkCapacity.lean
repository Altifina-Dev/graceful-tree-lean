import Cut.MixMarkAccounts

/-!
Only the union bound is needed for simultaneous availability
of the entries of a grouped contact. For an individual entry,
charge each omitMarkd mark to the corresponding lost marginal.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {X : Type*}

theorem simultaneous (p : Pick.Law X) (f g : X → Prop) :
    prob p f + prob p g - 1 ≤ prob p (fun x => f x ∧ g x) := by
  unfold prob
  rw [← p.avg_add,← p.avg_const 1,← p.avg_sub]
  apply p.avg_mono
  intro x _
  by_cases a : f x <;> by_cases b : g x <;> norm_num [a,b]

theorem omitMark (p : Pick.Law X) (f : X → Prop) (b : Bool) :
    prob p (fun x => b = true → ¬f x) = 1 - (if b then prob p f else 0) := by
  cases b
  · simp [prob]
  simp only [forall_const,if_true]
  unfold prob
  rw [← p.avg_const 1,← p.avg_sub]
  apply p.avg_congr
  intro x _
  by_cases a : f x <;> simp [a]

namespace Library
variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

theorem label_cap (j : ℤ) (zero : Bool) :
    1 - (p.freq c (.label j) + p.freq c (head path M j) +
      (if path then p.freq c (head path M (j-gap M)) else 0)) ≤
      p.fractionFree c zero (.label j) := by
  let q := Pick.menus (p.menu c)
  let f := p.mark c (.label j)
  let g := p.mark c (head path M j)
  let h := p.mark c (head path M (j-gap M))
  have a := simultaneous q (fun x => ¬f x)
    (fun x => ¬g x ∧ (path = true → ¬h x))
  have b := simultaneous q (fun x => ¬g x) (fun x => path = true → ¬h x)
  have link : p.fractionFree c zero (.label j) =
      prob q (fun x => ¬f x ∧ ¬g x ∧ (path = true → ¬h x)) := by
    apply prob_ext
    intro x _
    simp only [permit,accept,Store.mem_marked]
    rfl
  rw [link]
  change 1 - (prob q f + prob q g + (if path then prob q h else 0)) ≤ _
  have aux (t : p.State c → Prop) : prob q (fun x => ¬t x) = 1 - prob q t := by
    simpa using omitMark q t true
  rw [aux] at a
  rw [aux,omitMark] at b
  linarith

theorem length_cap (j : ℤ) (zero : Bool) :
    1 - (p.freq c (.length j) + (if zero then p.freq c (head path M j) else 0)) ≤
      p.fractionFree c zero (.length j) := by
  let q := Pick.menus (p.menu c)
  let f := p.mark c (.length j)
  let g := p.mark c (head path M j)
  have a := simultaneous q (fun x => true = true → ¬f x) (fun x => zero = true → ¬g x)
  rw [omitMark,omitMark,if_pos rfl] at a
  have link : p.fractionFree c zero (.length j) =
      prob q (fun x => (true = true → ¬f x) ∧ (zero = true → ¬g x)) := by
    apply prob_ext
    intro x _
    simp only [permit,accept,Store.mem_marked,forall_const]
    rfl
  rw [link]
  change 1 - (prob q f + (if zero then prob q g else 0)) ≤ _
  linarith

#print axioms label_cap
#print axioms length_cap

end Library
end
end Cut.MixMark
