import Cut.MixOpenScanPast

/-!
When an extra payment is needed at h, choose an unused branch
at depth at most h/4. For each old payment we exclude its
branch and a short interval of possible new right depths.
-/

namespace Cut.MixOpen.Scan
open Finset
open scoped Classical

variable {L G X x y h : ℕ} {B : Finset ℕ} {E : Finset Pair} {r : ℕ → ℕ}

def bad (G h : ℕ) (e : Pair) :=
  insert e.1 ((Icc (e.2-G) (e.2+G)).image (fun w => h-w))

theorem bad_size (G h : ℕ) (e : Pair) : (bad G h e).card ≤ 2*G+2 := by
  apply (card_insert_le _ _).trans
  apply le_trans (Nat.add_le_add_right card_image_le _)
  rw [Nat.card_Icc]
  omega

theorem bad_avoided {e : Pair} (low : x ≤ h) (a : x ∉ bad G h e) :
    x ≠ e.1 ∧ (h-x+G ≤ e.2 ∨ e.2+G ≤ h-x) := by
  rw [bad,mem_insert] at a
  refine ⟨fun eq => a (.inl eq),?_⟩
  by_contra! no
  exact a (.inr (mem_image.mpr ⟨h-x,mem_Icc.mpr (by omega),by omega⟩))

theorem Supply.choose (d : Supply L G X B) (lo : L ≤ h) (hi : h ≤ 3*X)
    (thin : L*E.card ≤ 10*h) :
    ∃ x ∈ B, 4*x ≤ h ∧ ∀ e ∈ E, x ≠ e.1 ∧ (h-x+G ≤ e.2 ∨ e.2+G ≤ h-x) := by
  let Z := E.biUnion (bad G h)
  let A := B.filter (fun x => 4*x ≤ h)
  have pos := d.gap
  have large := d.large
  have n : ¬ A ⊆ Z := by
    intro sub
    have le : A.card ≤ E.card*(2*G+2) :=
      (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun e _ => bad_size _ _ e))
    have cap := (Nat.mul_le_mul_left L (le.trans (Nat.mul_le_mul_left _ (by omega :
      2*G+2 ≤ 4*G))))
    rw [← Nat.mul_assoc,Nat.mul_comm _ (4*G)] at cap
    have cmp := ((d.enough h lo hi).trans cap).trans (Nat.mul_le_mul_left _ thin)
    have positive : 0 < G*h := Nat.mul_pos pos (lt_of_lt_of_le (by omega : 0 < L) lo)
    rw [Nat.mul_assoc,show 4*G*(10*h) = 40*(G*h) by ring] at cmp
    omega
  obtain ⟨x,hx,fresh⟩ := not_subset.mp n
  obtain ⟨b,early⟩ := mem_filter.mp hx
  exact ⟨_,b,early,fun e m => bad_avoided (by omega) (fun u =>
    fresh (mem_biUnion.mpr ⟨e,m,u⟩))⟩

theorem State.new_claim (s : State L G B x y E r) (d : Supply L G X B) (hx : x < X)
    (event : y ∈ targets E ∨ (x+1)%L = 0) (lo : x+y ≤ h) (hi : h ≤ x+y+1) :
    ∃ e : Pair, total e = h ∧ y < e.2 ∧ Claims L G B (insert e E) := by
  obtain ⟨low,right,few⟩ := s.can_pay event d.large
  obtain ⟨a,ma,early,ok⟩ := d.choose (low.trans lo) (hi.trans (s.room d.large hx))
    (s.size.trans (Nat.mul_le_mul_left _ lo))
  let e := (a,h-a)
  have sum : total e = h := by unfold e total; dsimp only; omega
  have cmp (b) (mb : b ∈ E) : e.2+G ≤ b.2 ∨ b.2+G ≤ e.2 := (ok _ mb).2
  refine ⟨e,sum,show y < h-a by omega,?_,?_,?_,?_,?_,?_⟩
  · intro b mb
    rcases mem_insert.mp mb with rfl|m
    · exact low.trans (lo.trans sum.ge)
    exact s.first _ m
  · intro b mb
    rcases mem_insert.mp mb with rfl|m
    · exact ma
    exact s.branches _ m
  · intro b mb
    rcases mem_insert.mp mb with rfl|m
    · exact show 3*a ≤ h-a by omega
    exact s.early _ m
  · intro b mb c mc eq
    rcases mem_insert.mp mb with rfl|m <;> rcases mem_insert.mp mc with rfl|n
    · rfl
    · exact ((ok _ n).1 eq).elim
    · exact ((ok _ m).1 eq.symm).elim
    exact s.once m n eq
  · intro b mb c mc ne
    rcases mem_insert.mp mb with rfl|m <;> rcases mem_insert.mp mc with rfl|n
    · contradiction
    · exact cmp _ n
    · exact (cmp _ m).symm
    exact s.spaced _ m _ n ne
  intro t
  by_cases small : t ≤ h
  · have eq : prefixAt (insert e E) t = prefixAt E t := by
      unfold prefixAt
      rw [filter_insert,if_neg (by omega : ¬ total e < t)]
    rw [eq]
    exact s.few t
  have le : (prefixAt (insert e E) t).card ≤ E.card+1 :=
    (card_filter_le _ _).trans (card_insert_le _ _)
  exact (Nat.mul_le_mul_left _ le).trans (few.trans (Nat.mul_le_mul_left _ (by omega)))

#print axioms State.new_claim

end Cut.MixOpen.Scan
