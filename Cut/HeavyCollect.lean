import Cut.HeavyPlace

/-!
The quota for the next group is determined before its parameter
is chosen. The old labels persist, so injectivity on the enlarged
set forces every newly chosen parameter to be fresh.
-/

namespace Cut.Heavy
open ScaleHigh Finset

variable {V : Type*} {A B H H' : Finset V} {t : V → ℕ} {S : ℤ} {n : ℕ}
    {f f' : V → Slot} {G : Finset ℤ} {c : ℤ → ℕ}

structure Covered (S : ℤ) (A : Finset V) (t : V → ℕ) (n : ℕ) (H : Finset V)
    (f : V → Slot) (G : Finset ℤ) (c : ℤ → ℕ) : Prop where
  bands : ∀ d ∈ G, Parameter S d
  room : n ≤ ∑ d ∈ G, c d
  sites : ∀ d ∈ G, ∀ i : Index, ∃ v ∈ A, v ∈ H ∧ f v = slot S d i ∧ 12*c d ≤ t v

theorem Covered.all (p : Covered S A t n H f G c) (d : ℤ) (hd : d ∈ G) (r : ℤ)
    (hr : (r.natAbs : ℤ) = d ∨ (r.natAbs : ℤ) = 2*d) (b : Bool) :
    ∃ v ∈ A, v ∈ H ∧ f v = reference S b r ∧ 12*c d ≤ t v := by
  obtain ⟨i,e⟩ := slot_cover S hr b
  rw [← e]
  exact p.sites d hd i

theorem Covered.mono (p : Covered S A t n H f G c) (sub : H ⊆ H')
    (eq : Set.EqOn f' f (H : Set V)) : Covered S A t n H' f' G c := by
  refine ⟨p.bands,p.room,?_⟩
  intro d hd i
  obtain ⟨v,hv,mem,e,big⟩ := p.sites d hd i
  exact ⟨v,hv,sub mem,(eq mem).trans e,big⟩

theorem Covered.widen (p : Covered S A t n H f G c) (sub : A ⊆ B) :
    Covered S B t n H f G c := by
  refine ⟨p.bands,p.room,?_⟩
  intro d hd i
  obtain ⟨v,hv,mem,e,big⟩ := p.sites d hd i
  exact ⟨v,sub hv,mem,e,big⟩

private theorem extend (p : Covered S A t n H f G c) (sub : H ⊆ H')
    (eq : Set.EqOn f' f (H : Set V)) (inj : Set.InjOn f' (H' : Set V))
    {d : ℤ} (h : Parameter S d) {m : ℕ} (g : Index ↪ V)
    (chosen : ∀ i, g i ∈ A ∧ g i ∉ H ∧ 12*m ≤ t (g i))
    (seen : ∀ i, g i ∈ H' ∧ f' (g i) = slot S d i) :
    ∃ c', Covered S A t (n+m) H' f' (insert d G) c' := by
  have fresh : d ∉ G := by
    intro hd
    let i : Index := (false,false,false)
    obtain ⟨v,_,mem,e,_⟩ := p.sites _ hd i
    have same := inj (seen i).1 (sub mem) ((seen i).2.trans ((eq mem).trans e).symm)
    exact (chosen i).2.1 (same.symm ▸ mem)
  let c' (r : ℤ) := if r = d then m else c r
  have keep (r : ℤ) (hr : r ∈ G) : c' r = c r :=
    if_neg (fun (e : r = d) => fresh (e ▸ hr))
  refine ⟨c',?_,?_,?_⟩
  · intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact h
    exact p.bands _ hr
  · rw [sum_insert fresh,sum_congr (rfl : G = G) keep,show c' d = m from if_pos rfl]
    rw [Nat.add_comm n]
    exact Nat.add_le_add le_rfl p.room
  intro r hr i
  rcases mem_insert.mp hr with rfl | hr
  · rw [show c' _ = m from if_pos rfl]
    exact ⟨g i,(chosen i).1,(seen i).1,(seen i).2,(chosen i).2.2⟩
  rw [keep r hr]
  exact (p.mono sub eq).sites r hr i

theorem collect (P : ℕ → Finset V → (V → Slot) → Prop)
    (q : Supply A t (groups S).toNat n) (start : ∃ H f, P 0 H f)
    (size : ∀ j H f, P j H f → H.card ≤ 6 + 16*j)
    (inj : ∀ j H f, P j H f → Set.InjOn f (H : Set V))
    (step : ∀ j H f, P j H f → j < (groups S).toNat → ∀ g : Index ↪ V,
      (∀ i, g i ∈ A ∧ g i ∉ H) → ∃ d H' f', Parameter S d ∧ H ⊆ H' ∧
        Set.EqOn f' f (H : Set V) ∧ (∀ i, g i ∈ H' ∧ f' (g i) = slot S d i) ∧
        P (j+1) H' f') :
    ∃ H f G c, P (groups S).toNat H f ∧ Covered S A t n H f G c := by
  obtain ⟨quota,room,choose⟩ := q
  have build (j : ℕ) (hj : j ≤ (groups S).toNat) :
      ∃ H f G c, P j H f ∧ Covered S A t (∑ i ∈ range j, quota i) H f G c := by
    induction j with
    | zero =>
      obtain ⟨H,f,ok⟩ := start
      exact ⟨H,f,∅,fun _ => 0,ok,by simp,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨H,f,G,c,ok,paid⟩ := ih (by omega)
      obtain ⟨g,fresh⟩ := choose j hj H (size _ _ _ ok) card_index
      obtain ⟨d,J,f',hd,sub,eq,seen,next⟩ :=
        step _ _ _ ok hj g (fun i => ⟨(fresh i).1,(fresh i).2.1⟩)
      obtain ⟨c',paid'⟩ := extend paid sub eq (inj _ _ _ next) hd g fresh seen
      rw [sum_range_succ]
      exact ⟨J,f',insert d G,c',next,paid'⟩
  obtain ⟨H,f,G,c,ok,paid⟩ := build _ le_rfl
  exact ⟨H,f,G,c,ok,paid.bands,room.trans paid.room,paid.sites⟩

#print axioms collect

end Cut.Heavy
