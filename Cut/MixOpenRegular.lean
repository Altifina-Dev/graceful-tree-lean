import Cut.MixOpenForest
import Cut.MixCloseBase

/-!
Regular vertices and the later order. The latter is certified
before any components are chosen. For every choice, a missed
component remains isolated from all chosen mobile vertices,
except where the degree bound alone already suffices.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open scoped Classical
noncomputable section

variable {T : Tree} {H m L V : Finset T.V} {F B : Board T}
    {X S Δ d K : ℕ} {path : Bool} {A : ℕ → Finset T.V}
    {f : T.V → T.V}

def early (T : Tree) (x : T.V) := univ.filter (fun y => T.R.depth y ≤ T.R.depth x)

structure Regular (F : Board T) (H m : Finset T.V) (f : T.V → T.V)
    (path : Bool) (K : ℕ) : Prop where
  sites : H ⊆ F.P
  closed : Closed T.R H
  away : Disjoint m F.P
  split : Split T.R mᶜ f K
  touch : ∀ x ∈ m, ∀ y ∈ F.P, T.G.Adj x y → y ∈ H
  narrow : path = true → ∀ x ∈ m, T.G.degree x ≤ 2

structure Later (F : Board T) (path : Bool) (X S Δ d : ℕ)
    (A : ℕ → Finset T.V) (m L V : Finset T.V) : Prop where
  layer : Disjoint L (F.P ∪ m)
  parity : Disjoint V (F.P ∪ m ∪ L)
  offers : ∀ j ≤ S/10, Disjoint (A j) (F.P ∪ m ∪ V)
  guard : ∀ j ≤ S/10, ∀ x ∈ A j, ∀ y ∈ m, ¬ T.G.Adj x y
  layer_empty : path = true → L = ∅
  high : ∀ x ∈ L, T.G.degree x ≤ Δ
  later : ∀ x, x ∉ F.P → x ∉ L → x ∉ V → T.G.degree x ≤ 3 ∨
    ((∀ y ∈ m, T.G.Adj x y → x ∈ m) ∧
      (near T.R (F.P ∪ L ∪ allOffers S A ∪ early T x) x).card ≤ 3)
  saved : Saved F path X d V

def chosen (m : Finset T.V) (f : T.V → T.V) (Q : Finset T.V) :=
  m.filter (fun x => f x ∈ Q)

theorem Regular.same (r : Regular F H m f path K) {x y : T.V}
    (hx : x ∈ m) (hy : y ∈ m) (e : T.G.Adj x y) : f x = f y :=
  r.split.parts x y (fun h => mem_compl.mp h hx) (fun h => mem_compl.mp h hy)
    (by rw [T.based.graph]; exact e)

theorem Regular.one (r : Regular F H m f path K) {x : T.V} (hx : x ∈ m) :
    (near T.R F.P x).card ≤ 1 := by
  apply le_trans _ (r.closed x (fun h => disjoint_left.mp r.away hx (r.sites h)))
  apply card_le_card
  intro y hy
  obtain ⟨m,e⟩ := mem_near.mp hy
  exact mem_near.mpr ⟨r.touch _ hx y m (by rw [T.based.graph] at e; exact e),e⟩

theorem near_degree (T : Tree) (P : Finset T.V) (x : T.V) :
    (near T.R P x).card ≤ T.G.degree x := by
  rw [← T.G.card_neighborFinset_eq_degree]
  apply card_le_card
  intro y h
  rw [SimpleGraph.mem_neighborFinset,← T.based.graph]
  exact (mem_near.mp h).2

theorem near_mono {P Q : Finset T.V} {x : T.V} (s : P ⊆ Q) :
    near T.R P x ⊆ near T.R Q x := filter_subset_filter _ s

theorem Later.prior (r : Later F path X S Δ d A m L V) (a : Regular F H m f path K)
    {Q : Finset T.V} (sub : B.P ⊆ F.P ∪ chosen m f Q)
    {x : T.V} (hx : x ∉ F.P ∪ chosen m f Q) (hl : x ∉ L) (hv : x ∉ V)
    (U : Finset T.V) :
    (near T.R (B.P ∪ L ∪ allOffers S A ∪
      U.filter (fun y => T.R.depth y ≤ T.R.depth x)) x).card ≤ 3 := by
  rcases r.later x (fun h => hx (mem_union_left _ h)) hl hv with low|⟨up,cap⟩
  · exact (near_degree _ _ _).trans low
  apply le_trans _ cap
  apply card_le_card
  intro y hy
  obtain ⟨hit,e⟩ := mem_near.mp hy
  refine mem_near.mpr ⟨?_,e⟩
  simp only [mem_union,mem_filter,early,mem_univ,true_and] at hit ⊢
  rcases hit with ((u|u)|u)|u
  · rcases mem_union.mp (sub u) with yes|yes
    · exact .inl (.inl (.inl yes))
    obtain ⟨my,fq⟩ := mem_filter.mp yes
    rw [T.based.graph] at e
    have mx := up y my e
    exact (hx (mem_union_right _ (mem_filter.mpr ⟨mx,(a.same mx my e).symm ▸ fq⟩))).elim
  · exact .inl (.inl (.inr u))
  · exact .inl (.inr u)
  exact .inr u.2

#print axioms Later.prior

end
end Cut.MixOpen
