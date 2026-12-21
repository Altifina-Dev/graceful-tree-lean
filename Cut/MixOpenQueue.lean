import Cut.MixOpenRequests

/-!
Request a highest-priority remaining vertex from each of two
sets per round. In particular every supplier prefix has a linear
bound on its largest local label, even when read in label order.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {L i k : ℕ} {A B H F J K : Finset T.V} {p q : T.V → ℤ}
    {d : T.V → ℕ}

noncomputable def ahead {V : Type*} (A : Finset V) (d : V → ℕ) (x : V) :=
  A.filter (fun v => d x ≤ d v)

def Gain {V : Type*} (A : Finset V) (d : V → ℕ) (H J : Finset V) :=
  ∀ x ∈ A, x ∉ J → ∃ y ∈ (ahead A d x ∩ J), y ∉ H

theorem State.best (g : State T L F k H p) (l : 0 < L) (c : Closed T.R F)
    (allowed : A ⊆ F) (d : T.V → ℕ) :
    ∃ J q, State T L F (k+1) J q ∧ H ⊆ J ∧ Set.EqOn q p H ∧ Gain A d H J := by
  by_cases some : (A \ H).Nonempty
  · obtain ⟨y,hy,big⟩ := exists_max_image _ d some
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    obtain ⟨J,q,s,sub,e,h⟩ := g.ask l c (allowed a)
    refine ⟨_,_,s,sub,e,?_⟩
    intro x hx no
    have old : x ∉ H := fun m => no (sub m)
    exact ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨a,big x (mem_sdiff.mpr ⟨hx,old⟩)⟩,h⟩,b⟩
  refine ⟨_,_,g.relax (by omega),Subset.rfl,fun _ _ => rfl,?_⟩
  exact fun x hx no => (some ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩).elim

def cap (L n : ℕ) := (30*(n : ℤ))*stride L

theorem cap_mono (L : ℕ) {n m : ℕ} (a : n ≤ m) : cap L n ≤ cap L m := by
  apply mul_le_mul_of_nonneg_right (by omega)
  unfold stride
  positivity

structure Queue (T : Tree) (A : Finset T.V) (d : T.V → ℕ) (L i : ℕ)
    (H : Finset T.V) (p : T.V → ℤ) : Prop where
  left : ∀ x ∈ A, x ∉ H → i ≤ (ahead A d x ∩ H).card
  upper : ∀ x ∈ A, x ∈ H → p x ≤ cap L (ahead A d x).card
  early : ∀ t ≤ i, min t A.card ≤ ((A ∩ H).filter (fun x => p x ≤ cap L t)).card

theorem Queue.start (A : Finset T.V) (d : T.V → ℕ) (L : ℕ) (x : T.V) :
    Queue T A d L 0 {x} (fun _ => 0) := by
  refine ⟨fun _ _ _ => Nat.zero_le _,?_,?_⟩
  · intro _ _ _
    unfold cap stride
    positivity
  intro _ _
  omega

theorem Queue.advance (u : Queue T A d L i H p)
    (s : State T L F (2*(i+1)+1) J q) (sub : H ⊆ J) (e : Set.EqOn q p H)
    (gain : Gain A d H J) : Queue T A d L (i+1) J q := by
  have step (x) (hx : x ∈ A) (no : x ∉ H) : i+1 ≤ (ahead A d x).card := by
    apply Nat.succ_le_of_lt (lt_of_le_of_lt (u.left x hx no) _)
    apply card_lt_card
    exact ⟨inter_subset_left,fun b => no (mem_inter.mp (b (mem_filter.mpr ⟨hx,le_rfl⟩))).2⟩
  have move (x) (hx : x ∈ A) (no : x ∉ J) : i+1 ≤ (ahead A d x ∩ J).card := by
    obtain ⟨y,hy,n⟩ := gain _ hx no
    apply Nat.succ_le_of_lt (lt_of_le_of_lt (u.left x hx (fun a => no (sub a))) _)
    exact card_lt_card ⟨inter_subset_inter Subset.rfl sub,fun b => n (mem_inter.mp (b hy)).2⟩
  have bound (x) (h : x ∈ J) : q x ≤ cap L (i+1) :=
    (s.bound h).trans (mul_le_mul_of_nonneg_right (by omega) (by unfold stride; positivity))
  refine ⟨move,?_,?_⟩
  · intro x hx a
    by_cases b : x ∈ H
    · rw [e b]
      exact u.upper _ hx b
    exact (bound _ a).trans (cap_mono L (step x hx b))
  intro t ht
  by_cases small : t ≤ i
  · apply (u.early t small).trans
    apply card_le_card
    intro x h
    obtain ⟨m,r⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨a,sub b⟩,by rw [e b]; exact r⟩
  rw [show t = i+1 by omega,filter_true_of_mem (fun x hx => bound x (mem_inter.mp hx).2)]
  by_cases done : A ⊆ J
  · rw [inter_eq_left.mpr done]
    exact min_le_right _ _
  obtain ⟨x,hx,n⟩ := not_subset.mp done
  exact (min_le_left _ _).trans ((move x hx n).trans
    (card_le_card (inter_subset_inter (filter_subset _ _) Subset.rfl)))

theorem Queue.done (u : Queue T A d L i H p) (h : A.card ≤ i) : A ⊆ H := by
  intro x hx
  by_contra no
  have sm : (ahead A d x ∩ H).card < A.card := by
    refine card_lt_card ⟨inter_subset_left.trans (filter_subset _ _),?_⟩
    exact fun b => no (mem_inter.mp (b hx)).2
  exact sm.not_ge (h.trans (u.left x hx no))

#print axioms Queue.advance

end Cut.MixOpen
