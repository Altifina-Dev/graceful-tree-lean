import Cut.Gradient

/-! The integer coefficient of a single perturbation in each outgoing cell. -/
namespace Cut.Rotation.Fresh

open Point List

abbrev Tag := Edge × Option Edge × ℕ
abbrev Values := Var → ℤ

def perturb (s : ℕ) (v : Values) (i : ℕ) : Pot :=
  fun a => v (if i = s then 0 else i, a)

def rwgt : Point → ℤ
  | r => -1
  | _ => 0

def twgt : Point → ℤ
  | t => 1
  | _ => 0

noncomputable def weights (e d : Edge) : Pair :=
  (rwgt (role e d.1) - rwgt (role e d.2),
   twgt (role e d.1) - twgt (role e d.2))

noncomputable def coeff (s : ℕ) (g : Tag) (a : Var) : ℤ :=
  match g.2.1 with
  | none => gradient s g.2.2 (-1,1) g.1 a
  | some e => gradient s g.2.2 (weights e g.1) e a

noncomputable def entry (s : ℕ) (S : Pot) (X : Orders) (g : Tag) (v : Values) : ℤ :=
  let F := frame s S (perturb s v)
  match g.2.1 with
  | none => read g.1 (draft F g.2.2)
  | some e => read g.1 ((turn F e (X e) g.2.2).first ∘ role e)

theorem shift_single (v : Values) (a b : Var) (t : ℤ) (hv : v a = 0) :
    Function.update v a t b = v b + (if a.1 = b.1 then (1:ℤ) else 0) *
      (if a.2 = b.2 then 1 else 0) * t := by
  by_cases h : a = b
  · subst b; simp [hv]
  · rw [Function.update_of_ne (Ne.symm h)]
    by_cases hw : a.1 = b.1
    · have he : a.2 ≠ b.2 := fun hh => h (Prod.ext hw hh)
      simp [he]
    · simp [hw]

theorem shift_read (s : ℕ) (v : Values) (a : Var) (t : ℤ) (hv : v a = 0)
    (S : Pot) (e : Edge) (i : ℕ) :
    read e (frame s S (perturb s (Function.update v a t)) i) =
      read e (frame s S (perturb s v) i) +
        (if a.1 = (if i = s then 0 else i) then (1:ℤ) else 0) * pole e a.2 * t := by
  simp only [frame,read,col,perturb,shift_single v a _ t hv,pole]
  ring

theorem shift_first {s i : ℕ} (hi : i < s) (v : Values) (a : Var) (t : ℤ)
    (hv : v a = 0) (S : Pot) (e : Edge) (xs : List ℤ) (b : Point) :
    (turn (frame s S (perturb s (Function.update v a t))) e xs i).first b =
      (turn (frame s S (perturb s v)) e xs i).first b +
        gradient s i (rwgt b,twgt b) e a * t := by
  cases b <;> simp only [turn,Line.first,Line.afterStep,carry,read_draft,
    shift_read s v a t hv,if_neg hi.ne,gradient,wave,next,rwgt,twgt]
  all_goals split_ifs <;> ring

theorem change {s : ℕ} (S : Pot) (X : Orders) (g : Tag) (hi : g.2.2 < s)
    (a : Var) (v : Values) (t : ℤ) (hv : v a = 0) :
    entry s S X g (Function.update v a t) =
      entry s S X g v + coeff s g a * t := by
  rcases g with ⟨d,_ | e,i⟩
  · change i < s at hi
    simp only [entry,coeff,read_draft,shift_read s v a t hv,if_neg hi.ne,gradient,wave,next]
    split_ifs <;> ring
  · simp only [entry,coeff,read,col,Function.comp_apply,shift_first hi v a t hv,weights,
      gradient,wave]
    split_ifs <;> ring

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.change
