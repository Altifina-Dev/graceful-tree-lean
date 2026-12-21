import Cut.Change

/-! The three or six columns of cells used in the perturbation argument. -/
namespace Cut.Rotation.Fresh

open List Point

def cells (s : ℕ) (es : List Edge) (d : Edge) : List Tag :=
  ((es.map some) ++ [none]).flatMap fun e => (range s).map fun i => (d,e,i)

def Live (s : ℕ) (es : List Edge) (g : Tag) :=
  g.1 ∈ es ∧ (∀ e, g.2.1 = some e → e ∈ es) ∧ g.2.2 < s

theorem mem_cells {s : ℕ} {es : List Edge} {d : Edge} {g : Tag} :
    g ∈ cells s es d ↔ g.1 = d ∧ (∀ e, g.2.1 = some e → e ∈ es) ∧ g.2.2 < s := by
  rcases g with ⟨a,_|e,i⟩ <;> simp [cells] <;> grind

theorem read_cells (s : ℕ) (S : Pot) (X : Orders) (es : List Edge) (d : Edge) (v : Values) :
    (cells s es d).map (fun g => entry s S X g v) =
      (outgoing s (frame s S (perturb s v)) X es).map (read d) := by
  induction es with
  | nil => simp [cells,entry,outgoing,Function.comp_def]
  | cons e es ih =>
    have h : cells s (e::es) d =
        ((range s).map fun i => (d,some e,i)) ++ cells s es d := by simp [cells]
    rw [h,map_append,ih]
    simp only [outgoing,flatMap_cons,map_append,append_assoc]
    simp only [turns,map_map,Function.comp_def,entry]

theorem no_self {es : List Edge} (ho : Oriented es) {e : Edge} (he : e ∈ es) :
    e.1 ≠ e.2 := by
  have hn : e.swap ∉ es := ho _ _ he
  intro h
  have hh : e.swap = e := Prod.ext h.symm h
  exact hn (hh.symm ▸ he)

theorem weight_ne {es : List Edge} (ho : Oriented es) {e d : Edge}
    (he : e ∈ es) (hd : d ∈ es) (hne : d ≠ e) : weights e d ≠ (0,0) := by
  obtain ⟨ha,hb⟩ := role_spec (no_self ho he)
  have hc := (role e).injective.ne (no_self ho hd)
  have hu : ¬ (role e d.1 = p ∧ role e d.2 = q) := by
    rw [← ha,← hb]
    exact fun h => hne (Prod.ext ((role e).injective h.1) ((role e).injective h.2))
  have hv : ¬ (role e d.1 = q ∧ role e d.2 = p) := by
    rw [← ha,← hb]
    intro h
    have hh : d = e.swap := Prod.ext ((role e).injective h.1) ((role e).injective h.2)
    rw [hh] at hd
    exact ho _ _ he hd
  unfold weights
  generalize role e d.1 = a, role e d.2 = b at *
  cases a <;> cases b <;> first | contradiction | decide

theorem request (s : ℕ) (S : Pot) (X : Orders) (d : Edge) (i : ℕ) (v : Values)
    (hd : d.1 ≠ d.2) : entry s S X (d,some d,i) v = atIndex (X d) i := by
  obtain ⟨ha,hb⟩ := role_spec hd
  simp only [entry,read,col,Function.comp_apply,ha,hb]
  exact Line.target_first _

theorem zero_request (s : ℕ) (d : Edge) (i : ℕ) (a : Var)
    (hd : d.1 ≠ d.2) : coeff s (d,some d,i) a = 0 := by
  obtain ⟨ha,hb⟩ := role_spec hd
  simp [coeff,gradient,wave,weights,ha,hb,rwgt,twgt]

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.read_cells
