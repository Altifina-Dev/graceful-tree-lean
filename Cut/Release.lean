import Cut.Rotation
import Mathlib.Logic.Equiv.Basic

/-! Composition of the column rotations. No assumptions on equality of
entries are made in this multiset calculation. -/

namespace Cut.Rotation
open Point List

abbrev Edge := Point × Point

def read (e : Edge) : Pot → ℤ := col e.1 e.2

def Oriented (es : List Edge) := ∀ a b, (a,b) ∈ es → (b,a) ∉ es

theorem reindex {a b : Point} (hne : a ≠ b) :
    ∃ f : Equiv.Perm Point, f a = p ∧ f b = q := by
  let g := Equiv.swap a p
  have ha : g a = p := by simp [g]
  have hb : p ≠ g b := ha ▸ g.injective.ne hne
  refine ⟨g.trans (Equiv.swap (g b) q),?_,?_⟩
  · rw [Equiv.trans_apply,ha]
    exact Equiv.swap_apply_of_ne_of_ne hb (by decide)
  · simp

theorem exchange {e : Edge} {xs ys : List ℤ} (hne : e.1 ≠ e.2)
    (len : xs.length = ys.length) (sum : xs.sum = ys.sum) (c : ℤ) :
    ∃ A B : List Pot, A.map (read e) = xs ∧ B.map (read e) = ys ∧
      ∀ d : Edge, d ≠ e → d ≠ e.swap → (A.map (read d)).Perm (B.map (read d)) := by
  rcases e with ⟨a,b⟩
  obtain ⟨f,ha,hb⟩ := reindex (a := a) (b := b) hne
  obtain ⟨A,B,hx,hy,hc⟩ := swap_column len sum c
  let back := fun l : Pot => l ∘ f
  have H (L : List Pot) (u v : Point) :
      (L.map back).map (read (u,v)) = L.map (col (f u) (f v)) := by
    rw [map_map]; rfl
  refine ⟨A.map back,B.map back,by rw [H,ha,hb,hx],by rw [H,ha,hb,hy],?_⟩
  rintro ⟨u,v⟩ h₁ h₂
  rw [H,H]
  apply hc
  rw [← ha, ← hb]
  simpa only [Ne,f.injective.eq_iff, Prod.mk.injEq, Prod.swap_prod_mk] using And.intro h₁ h₂

/-- Start with a list of compatible rows. For each column in any order
replace its values by the requests. Other columns remain unchanged. -/
theorem batches (es : List Edge) (ho : Oriented es) (draft : List Pot)
    (req : Edge → List ℤ) (c : Edge → ℤ)
    (h : ∀ e ∈ es, (req e).length = draft.length ∧
      (req e).sum = (draft.map (read e)).sum)
    (work : List Edge) (sub : work ⊆ es) (nd : work.Nodup) :
    ∃ A B : List Pot, ∀ e ∈ es, (A.map (read e)).Perm
      ((if e ∈ work then req e else draft.map (read e)) ++ B.map (read e)) := by
  induction work with
  | nil => exact ⟨draft,[],fun _ _ => by simp⟩
  | cons e work ih =>
    obtain ⟨no,nd⟩ := nodup_cons.mp nd
    obtain ⟨A,B,hAB⟩ := ih (fun _ hx => sub (mem_cons_of_mem _ hx)) nd
    have he := sub (mem_cons_self (a := e) (l := work))
    have hh := h e he
    have hn (z : Edge) (hz : z ∈ es) : z.swap ∉ es := ho _ _ hz
    have hne : e.1 ≠ e.2 := by
      intro heq
      have hw : e.swap = e := Prod.ext heq.symm heq
      exact hn e he (hw.symm ▸ he)
    obtain ⟨P,Q,hp,hq,other⟩ := exchange (e := e) (ys := draft.map (read e)) hne
      (by rw [length_map, hh.1]) hh.2 (c e)
    refine ⟨P ++ A, Q ++ B, ?_⟩
    intro d hd
    rw [map_append,map_append]
    have ticket := hAB d hd
    by_cases hde : d = e
    · subst d
      rw [if_neg no] at ticket
      rw [if_pos (mem_cons_self ..),hp,hq]
      exact ticket.append_left _
    · have hds : d ≠ e.swap := fun eq => hn e he (eq ▸ hd)
      simp only [mem_cons,hde,false_or]
      refine ((other d hde hds).append ticket).trans ?_
      exact perm_append_comm_assoc _ _ _

theorem release (es : List Edge) (ho : Oriented es) (nd : es.Nodup)
    (draft : List Pot) (req : Edge → List ℤ) (c : Edge → ℤ)
    (h : ∀ e ∈ es, (req e).length = draft.length ∧
      (req e).sum = (draft.map (read e)).sum) :
    ∃ A B : List Pot, ∀ e ∈ es, (A.map (read e)).Perm (req e ++ B.map (read e)) := by
  obtain ⟨A,B,hAB⟩ := batches es ho draft req c h es (fun _ hx => hx) nd
  exact ⟨A,B,fun e he => by simpa only [if_pos he] using (hAB e he)⟩

end Cut.Rotation

#print axioms Cut.Rotation.release
