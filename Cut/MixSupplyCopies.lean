import Cut.MixSupplyShapes

/-!
When a single supplier accounts for linearly many roots, keep just
those roots. Otherwise the largest contribution tends to zero as
a fraction of the order. Discarding all small contributions still
leaves linearly many roots.
-/

namespace Cut.MixSupply
open G57 Slice Filter Finset
open scoped Classical

namespace Tree
variable (T : Tree)

noncomputable def abundant (s : Finset T.V) (k : ℕ) :=
  s.filter (fun x => k ≤ (T.down s (T.R.parent x)).card)

theorem enough (s : Finset T.V) (k : ℕ) {x : T.V} (hx : x ∈ T.abundant s k) :
    k ≤ (T.down (T.abundant s k) (T.R.parent x)).card := by
  obtain ⟨_,low⟩ := mem_filter.mp hx
  refine low.trans (card_le_card ?_)
  intro y hy
  obtain ⟨mem,e⟩ := T.mem_down.mp hy
  exact T.mem_down.mpr ⟨mem_filter.mpr ⟨mem,e.symm ▸ low⟩,e⟩

theorem weak_bound (s H : Finset T.V) (k : ℕ) (hit : ∀ x ∈ s, T.R.parent x ∈ H) :
    (s \ T.abundant s k).card ≤ k*H.card := by
  let w := s \ T.abundant s k
  have b (x : T.V) : (T.down w x).card ≤ k := by
    by_cases small : (T.down s x).card ≤ k
    · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans small
    rw [card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)]
    · exact Nat.zero_le _
    intro y hy
    obtain ⟨mem,e⟩ := T.mem_down.mp hy
    obtain ⟨m,n⟩ := mem_sdiff.mp mem
    exact n (mem_filter.mpr ⟨m,by rw [e]; omega⟩)
  rw [← T.down_total (s := w) (t := H) (fun _ hx => hit _ (mem_sdiff.mp hx).1)]
  have sum := sum_le_card_nsmul H (fun x => (T.down w x).card) k (fun x _ => b x)
  rwa [smul_eq_mul,mul_comm] at sum

end Tree

structure Copies (T : Family) (H : Sets T) : Prop where
  supply : ∃ (s : Sets T) (k : ℕ) (p : Fin k × (Fin k → Fin k)) (m : ℕ → ℕ),
    2 ≤ k ∧ Linear (orders T) (fun i => (s i).card) ∧ Grows m ∧
    (∀ i, ∀ x ∈ s i, x ∈ (T i).copies (H i) ∧ (T i).shape x p ∧
      m i ≤ ((T i).down (s i) ((T i).R.parent x)).card) ∧
    ((∀ i, ∃ y, ∀ x ∈ s i, (T i).R.parent x = y) ∨
      ∃ b, Tiny (orders T) b ∧ ∀ i y, ((T i).down (s i) y).card ≤ b i)

theorem copies {T : Family} {H : Sets T} (a : Mixed T) (h : Hubs T H)
    (many : Linear (orders T) (fun i => ((T i).roots (H i)).card)) : Copies T H := by
  obtain ⟨k,p,s,two,linear,shape⟩ := identical_copies a h many
  have max (i : ℕ) : ∃ y, ∀ z, ((T i).down (s i) z).card ≤ ((T i).down (s i) y).card := by
    obtain ⟨x,_,hi⟩ := exists_max_image univ (fun z => ((T i).down (s i) z).card)
      ⟨(T i).R.root,mem_univ _⟩
    exact ⟨x,fun z => hi z (mem_univ _)⟩
  choose hub best using max
  let single (i : ℕ) := (T i).down (s i) (hub i)
  constructor
  rcases tiny_or_linear (orders T) (fun i => (single i).card) with tiny|big
  · obtain ⟨m,slow,drop⟩ := h.tiny.slow
    let r (i : ℕ) := (T i).abundant (s i) (m i)
    refine ⟨r,k,p,m,two,?_,slow,?_,.inr ⟨_,tiny,?_⟩⟩
    · refine linear.keep drop (Eventually.of_forall ?_)
      intro i
      have b : (s i \ r i).card ≤ m i * (H i).card :=
        (T i).weak_bound _ _ _ (fun x hx =>
          ((T i).mem_roots.mp ((T i).mem_copies.mp (shape i x hx).1).1).2.2)
      have := le_card_sdiff (r i) (s i)
      omega
    · intro i x hx
      obtain ⟨cl,sh⟩ := shape i x (mem_filter.mp hx).1
      exact ⟨cl,sh,(T i).enough _ _ hx⟩
    intro i y
    have sub : r i ⊆ s i := filter_subset _ _
    exact (card_le_card (filter_subset_filter _ sub)).trans (best i y)
  refine ⟨single,k,p,_,two,big,big.grows a.grows,?_,.inl ?_⟩
  · intro i x hx
    obtain ⟨mem,eq⟩ := (T i).mem_down.mp hx
    obtain ⟨cl,sh⟩ := shape i x mem
    refine ⟨cl,sh,card_le_card ?_⟩
    intro y hy
    exact (T i).mem_down.mpr ⟨hy,((T i).mem_down.mp hy).2.trans eq.symm⟩
  exact fun i => ⟨hub i,fun x hx => ((T i).mem_down.mp hx).2⟩

#print axioms copies

end Cut.MixSupply
