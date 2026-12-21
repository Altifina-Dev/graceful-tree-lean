import Cut.MixOpenStock

/-!
Right depths from 2X onward carry planned deficits in increasing
order. At every threshold the number of skipped deficits is bounded
by the local label that would have been reached with no shifts.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Prefix (X S D : ℕ) (u : ℕ → ℕ) : Prop where
  start : X ≤ 2
  grow : ∀ i j, i ≤ j → j < S → u i ≤ u j
  small : ∀ i < S, D*u i ≤ i

def plan (X : ℕ) (u : ℕ → ℕ) (y : ℕ) := y + X + u (y-2*X)

def depths (X S : ℕ) := Ico (2*X) S

def gaps (X S : ℕ) (u : ℕ → ℕ) :=
  Ico (3*X) S \ (depths X S).image (plan X u)

variable {X S D : ℕ} {u : ℕ → ℕ}

theorem Prefix.mono (a : Prefix X S D u) {i j : ℕ} (h : i < j) (b : j < S) :
    plan X u i < plan X u j := by
  have := a.grow (i-2*X) (j-2*X) (by omega) (by omega)
  unfold plan
  omega

theorem Prefix.inj (a : Prefix X S D u) :
    Set.InjOn (plan X u) (depths X S) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact ((a.mono h (mem_Ico.mp hj).2).ne e).elim
  · exact h
  exact ((a.mono h (mem_Ico.mp hi).2).ne e.symm).elim

theorem Prefix.count (a : Prefix X S D u) {h : ℕ} (hs : h ≤ S) :
    D*((gaps X S u) ∩ range h).card ≤ h := by
  by_cases pos : h = 0
  · simp [pos]
  let r := u (h-1)
  let Y := Ico (2*X) (h-X-r)
  have sub : Y ⊆ depths X S := by
    intro y hy
    obtain ⟨v,w⟩ := mem_Ico.mp hy
    exact mem_Ico.mpr ⟨v,by omega⟩
  have within : Y.image (plan X u) ⊆ Ico (3*X) h := by
    intro k hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    obtain ⟨v,w⟩ := mem_Ico.mp hy
    have le : u (y-2*X) ≤ r := a.grow _ _ (by omega) (by omega)
    rw [plan]
    exact mem_Ico.mpr (by omega)
  have miss : (gaps X S u ∩ range h) ⊆ Ico (3*X) h \ Y.image (plan X u) := by
    intro k hk
    obtain ⟨g,b⟩ := mem_inter.mp hk
    obtain ⟨m,n⟩ := mem_sdiff.mp g
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp m).1,mem_range.mp b⟩,
      fun e => n ((image_mono (plan X u) sub) e)⟩
  have le := card_le_card miss
  rw [card_sdiff_of_subset within,card_image_of_injOn
    (show Set.InjOn (plan X u) Y from fun _ i _ j => a.inj (sub i) (sub j)),
    Nat.card_Ico] at le
  unfold Y at le
  rw [Nat.card_Ico] at le
  apply (Nat.mul_le_mul_left D (show (gaps X S u ∩ range h).card ≤ r by omega)).trans
  exact (a.small _ (by omega : h-1 < S)).trans (by omega)

theorem Prefix.gap (a : Prefix X S D u) {h : ℕ} (m : h ∈ gaps X S u) :
    h < S ∧ D ≤ h+1 ∧ D*(gaps X S u ∩ range h).card ≤ h := by
  have b := (mem_Ico.mp (mem_sdiff.mp m).1).2
  have pos : 1 ≤ (gaps X S u ∩ range (h+1)).card :=
    card_pos.mpr ⟨h,mem_inter.mpr ⟨m,mem_range.mpr (by omega)⟩⟩
  have le := Nat.mul_le_mul_left D pos
  rw [Nat.mul_one] at le
  exact ⟨b,le.trans (a.count b),a.count b.le⟩

theorem Prefix.total (a : Prefix X S D u) : D*(gaps X S u).card ≤ S := by
  have sub : gaps X S u ⊆ range S :=
    fun _ e => mem_range.mpr (mem_Ico.mp (mem_sdiff.mp e).1).2
  simpa only [inter_eq_left.mpr sub] using a.count (h := S) le_rfl

theorem Stock.start {T : Tree} {A B : Finset T.V} {L m : ℕ} {p : T.V → ℤ}
    (a : Stock T A B L m p) (large : 60*D*L^3 ≤ m) (x : X ≤ 2) (s : S ≤ B.card) :
    ∃ (r : ℕ → T.V) (u : ℕ → ℕ), Order B (fun v => p (T.R.parent v)) r ∧
      Prefix X S D u ∧ ∀ i < S, (u i : ℤ) = p (T.R.parent (r i)) := by
  obtain ⟨r,o⟩ := ordered B (fun v => p (T.R.parent v)) T.R.root
  refine ⟨r,fun i => (p (T.R.parent (r i))).toNat,o,⟨x,?_,?_⟩,?_⟩
  · intro i j ij e
    exact Int.toNat_le_toNat (o.sorted _ _ ij (e.trans_le s))
  · exact fun _ e => a.uniform o large (e.trans_le s)
  intro i e
  exact Int.toNat_of_nonneg (a.pos _ (a.group _ (o.mem (e.trans_le s))))

#print axioms Prefix.gap
#print axioms Prefix.total
#print axioms Stock.start

end Cut.MixOpen
