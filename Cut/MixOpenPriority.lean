import Cut.MixOpenQueue

/-!
The requests cover both priority sets. The bounds survive every
later site insertion because all earlier labels are retained.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Priority {V : Type*} (A : Finset V) (d : V → ℕ) (L : ℕ) (p : V → ℤ) : Prop where
  upper : ∀ x ∈ A, p x ≤ cap L (ahead A d x).card
  rank : ∀ x ∈ A, p x ≤ cap L ((A.filter (fun v => p v < p x)).card + 1)

variable {T : Tree} {L i k : ℕ} {A B H F J : Finset T.V} {p q : T.V → ℤ}
    {d : T.V → ℕ}

theorem Queue.priority (u : Queue T A d L i H p) (h : A.card ≤ i) :
    Priority A d L p := by
  refine ⟨fun x hx => u.upper x hx (u.done h hx),?_⟩
  intro x hx
  let C := A.filter (fun v => p v < p x)
  have size : C.card < A.card := by
    refine card_lt_card ⟨filter_subset _ _,?_⟩
    exact fun b => lt_irrefl _ (mem_filter.mp (b hx)).2
  by_contra! no
  have count := u.early (C.card+1) (by omega)
  rw [min_eq_left size] at count
  have impossible : C.card+1 ≤ C.card := by
    apply count.trans
    apply card_le_card
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_inter.mp a).1,b.trans_lt no⟩
  omega

theorem Priority.keep {V : Type*} {A : Finset V} {d : V → ℕ} {p q : V → ℤ}
    (a : Priority A d L p) (e : Set.EqOn q p A) : Priority A d L q := by
  constructor
  · intro x hx
    rw [e hx]
    exact a.upper _ hx
  intro x hx
  rw [e hx]
  have same : A.filter (fun v => q v < p x) = A.filter (fun v => p v < p x) := by
    exact filter_congr fun v h => by rw [e h]
  rw [same]
  exact a.rank _ hx

theorem alternate (l : 0 < L) (c : Closed T.R F) (a : A ⊆ F) (b : B ⊆ F)
    (d f : T.V → ℕ) {x : T.V} (hx : x ∈ A) (i : ℕ) :
    ∃ H p, State T L F (2*i+1) H p ∧ x ∈ H ∧ p x = 0 ∧
      Queue T A d L i H p ∧ Queue T B f L i H p := by
  induction i with
  | zero =>
    exact ⟨_,_,start (a hx),mem_singleton_self _,rfl,Queue.start _ _ _ _,Queue.start _ _ _ _⟩
  | succ i ih =>
    obtain ⟨H,p,s,m,z,u,v⟩ := ih
    obtain ⟨J,q,t,r,e,g⟩ := s.best l c a d
    obtain ⟨K,w,j,r',e',g'⟩ := t.best l c b f
    have state : State T L F (2*(i+1)+1) K w := j.relax (by omega)
    have sub := r.trans r'
    have eq : Set.EqOn w p H := fun _ h => (e' (r h)).trans (e h)
    refine ⟨_,_,state,sub m,(eq m).trans z,u.advance state sub eq ?_,v.advance state sub eq ?_⟩
    · intro y hy n
      obtain ⟨y,h,k⟩ := g y hy (fun m => n (r' m))
      exact ⟨y,inter_subset_inter Subset.rfl r' h,k⟩
    intro y hy n
    obtain ⟨y,h,k⟩ := g' y hy n
    exact ⟨y,h,fun m => k (r m)⟩

theorem place (l : 0 < L) (c : Closed T.R F) (a : A ⊆ F) (b : B ⊆ F)
    (d f : T.V → ℕ) {x : T.V} (hx : x ∈ A) {E : Finset T.V} (extra : E ⊆ F) :
    ∃ H p, State T L F (2*max A.card B.card + 1 + E.card) H p ∧ p x = 0 ∧
      A ⊆ H ∧ B ⊆ H ∧ E ⊆ H ∧ Priority A d L p ∧ Priority B f L p := by
  obtain ⟨H,p,s,m,z,u,v⟩ := alternate l c a b d f hx (max A.card B.card)
  obtain ⟨J,q,t,r,e,g⟩ := s.askAll l c extra
  have ha := u.done (le_max_left _ _)
  have hb := v.done (le_max_right _ _)
  exact ⟨_,_,t,(e m).trans z,ha.trans r,hb.trans r,g,
    (u.priority (le_max_left _ _)).keep (fun _ h => e (ha h)),
    (v.priority (le_max_right _ _)).keep (fun _ h => e (hb h))⟩

#print axioms place

end Cut.MixOpen
