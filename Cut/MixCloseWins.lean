import Cut.MixCloseAccuracy

/-!
The successful list counts from a certified selection dominate
each opening, long-edge and middle exclusion count. At the
opening use the whole cutoff in the denominator of the error.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixMenu (Rates)
open scoped Classical
noncomputable section

variable {T : Tree} {F B : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
  {path : Bool} {W : Finset (Window T)} {marked : Finset Asset}
  {r M S d L u cap : ℕ} {ψ δ ε : ℝ} {c : Rates (MixMark.width r)}

theorem start_lists (a : Accuracy c d δ) (menu : Menu T F.P F.p M S L A z)
    (test : MixMark.Library.Success (offerCases S) A (offerAsk z) marked c.ψ ε)
    (lo : 20 ≤ u) (cut : u ≤ S/10) (supply : u ≤ S/(200*L)) (err : ε ≤ δ*u)
    (miss : (missed B M u:ℝ) ≤ 2*(δ*u)) :
    StartLists B M u A z marked := by
  intro j hj
  have room := hj.le.trans cut
  have bound : 1*((4:ℕ)+1:ℝ)*δ < c.ψ := by norm_num; linarith [a.begin,a.pos]
  have size : (u:ℝ) ≤ 1*(A j).card := by
    rw [one_mul]
    exact Nat.cast_le.mpr (supply.trans (menu.many j room))
  refine enough_wins (a := 4) (by norm_num) (by omega) bound c.pos.le size
    (test j (mem_offerCases.mpr room)) ?_ err
  have old := Nat.cast_le (α := ℝ) |>.mpr (missed_mono B M hj.le)
  push_cast
  linarith

theorem long_lists (a : Accuracy c d δ)
    (test : MixMark.Library.Success (longCases path M) (longList path M)
      (longAsk path M) marked (c.ψ^4) ε) (err : ε ≤ δ*u)
    (miss : ∀ j, u ≤ j → j ≤ limit M → (missed B M j:ℝ) ≤ 2*(δ*j))
    (block : ∀ j, u ≤ j → j < limit M →
      ((blocked B path W M j marked).card:ℝ) ≤ 70*(δ*j)) :
    LongLists B path W M u marked := by
  intro i hi le
  have j := (mem_longCases.mp hi).1
  have top := (mem_longCases.mp hi).2.1
  have bound : 10*((164:ℕ)+1:ℝ)*δ < c.ψ^4 := by norm_num; linarith [a.long,a.pos]
  have size : (i.1:ℝ) ≤ 10*(longList path M i).card := by exact_mod_cast longList_size hi
  refine enough_wins (a := 164) (by norm_num) (by omega) bound (by positivity) size
    (test i hi) ?_ (err.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) a.pos.le))
  push_cast
  linarith only [miss _ le top.le,block _ le top]

theorem middle_lists (p : 0 < ψ) (bound : δ ≤ midLimit d ψ) (size : 100*(d*d+1) ≤ M)
    (test : MixMark.Library.Success (middleCases M d) (middleList M) middleAsk
      marked (ψ^middleLoad d) ε) (err : ε ≤ δ*M) (spent : (cap:ℝ) ≤ 16*(δ*M)) :
    MiddleLists M d cap marked := by
  intro i hi
  have len : (M:ℝ) ≤ 20*(middleList M i).card := by exact_mod_cast middleList_size size hi
  refine enough_wins (a := 16*middleLoad d) (n := 20) (by norm_num) (by omega) ?_
    (by positivity) len (test i hi) ?_ err
  · push_cast
    exact midLimit_strict p bound
  push_cast
  linarith only [mul_le_mul_of_nonneg_left spent (Nat.cast_nonneg (α := ℝ) (middleLoad d))]

#print axioms start_lists
#print axioms long_lists
#print axioms middle_lists

end
end Cut.MixClose
