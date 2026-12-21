import Cut.WidthLate

/-!
Two prefix estimates by the same incidence formula. A sign on each
list distinguishes their counts. Taking both signs positive instead
compares their total with twice the number of small payments.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening Opening.Prepare

variable {m K J B E h g N W a t D : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {px py pm : List ℕ} {es : List Opening.Edge}
    {s : Bool}

def test (t i : ℕ) : ℤ := if i < t then 1 else 0
def signed (px : List ℕ) (t i : ℕ) := if i ∈ px then test t i else -(test t i)
def hits (t : ℕ) (e : Opening.Edge) := cut t e.left e.right
def numCuts (t : ℕ) (es : List Opening.Edge) := (es.map (hits t)).sum

theorem test_before (t : ℕ) (xs : List ℕ) :
    (xs.map (test t)).sum = (before t xs:ℤ) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : i < t <;> simp [test,before,h,add_comm]

theorem signed_before (t : ℕ) (clean : ∀ i ∈ py, i ∉ px) :
    (px.map (signed px t)).sum = (before t px:ℤ) ∧
    (py.map (signed px t)).sum = -(before t py:ℤ) := by
  constructor
  · rw [← test_before]
    refine congrArg List.sum (List.map_congr_left ?_)
    exact fun i hi => if_pos hi
  · rw [← test_before]
    induction py with
    | nil => simp
    | cons i ys ih =>
      have h := ih (fun j hj => clean j (List.mem_cons_of_mem _ hj))
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,h,signed,
        if_neg (clean i (List.mem_cons_self ..))]
      omega

theorem Degree.small (deg : Degree I s px py pm es) (hm : 3 ≤ m)
    (f : ℕ → ℤ) (bound : ∀ i, |f i| ≤ 1) :
    |Opening.balance f px py pm es| ≤ 5*(m:ℤ) := by
  rw [deg]
  let w := fun x => f (I.rank s x)-f (I.rank s (I.parent x))
  have small : ∑ x ∈ I.children s, |w x| ≤ ∑ _ ∈ I.children s, (2:ℤ) := by
    apply Finset.sum_le_sum
    intro x _
    exact (abs_sub _ _).trans (add_le_add (bound _) (bound _))
  rw [sum_const,nsmul_eq_mul] at small
  have b := (Finset.abs_sum_le_sum_abs w (I.children s)).trans small
  have h := children_count I s hm
  exact (abs_add_le _ _).trans ((add_le_add (bound _) b).trans (by omega))

theorem mark_count (few : pm.length ≤ 3*m) (f : ℕ → ℤ) (bound : ∀ i, |f i| ≤ 1) :
    |(pm.map f).sum| ≤ 3*(m:ℤ) := by
  have le (xs : List ℕ) : |(xs.map f).sum| ≤ (xs.length:ℤ) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_comm (xs.length:ℤ)]
      exact (abs_add_le _ _).trans (add_le_add (bound _) ih)
  exact (le pm).trans (by omega)

theorem edge_sum (f : ℕ → ℤ) (g' : ℕ → ℤ)
    (cross : ∀ p q, Opening.Edge.cross p q ∈ es →
      |f p + f q - g' (p+q)| ≤ cut t p q)
    (exception : ∀ p j, Opening.Edge.exception p j ∈ es →
      |f p + f (p+j+1) - g' j| ≤ 2) :
    |(es.map (fun e => f e.left+f e.right)).sum -
      ((es.map Opening.Edge.payment).map g').sum| ≤ (numCuts t es:ℤ)+2*numSpecial es := by
  induction es with
  | nil => simp [numCuts,numSpecial]
  | cons e es ih =>
    have prev := ih (fun p q h => cross p q (List.mem_cons_of_mem _ h))
      (fun p j h => exception p j (List.mem_cons_of_mem _ h))
    have step : |f e.left + f e.right - g' e.payment| ≤
        (hits t e:ℤ)+2*special e := by
      cases e with
      | cross p q => simpa [hits,special,Opening.Edge.left,Opening.Edge.right,Opening.Edge.payment]
          using cross p q (List.mem_cons_self ..)
      | exception p j =>
        exact (exception p j (List.mem_cons_self ..)).trans (by rw [special]; omega)
    simp only [numCuts,numSpecial,List.map_cons,List.sum_cons,Nat.cast_add] at prev ⊢
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add step prev).trans (by omega))

#print axioms signed_before
#print axioms Degree.small
#print axioms edge_sum

def splitLists (px py : List ℕ) (es : List Opening.Edge) :=
  (∀ i ∈ py, i ∉ px) ∧ ∀ x y, Opening.Edge.cross x y ∈ es →
    (x ∈ px ∧ y ∈ py) ∨ (x ∈ py ∧ y ∈ px)

theorem signed_edge (spl : splitLists px py es) (t : ℕ) :
    |(es.map (fun e => signed px t e.left+signed px t e.right)).sum| ≤
      (numCuts t es:ℤ)+2*numSpecial es := by
  have he : (((es.map Opening.Edge.payment).map (fun _ => (0:ℤ))).sum) = 0 := by
    generalize es.map Opening.Edge.payment = xs
    induction xs <;> simp [*]
  rw [← sub_zero (List.sum _),← he]
  apply edge_sum
  · intro x y he'
    rw [abs_le]
    rcases spl.2 x y he' with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · simp only [signed,if_pos hl,if_neg (spl.1 _ hr),test,cut]
      split_ifs <;> omega
    · simp only [signed,if_neg (spl.1 _ hl),if_pos hr,test,cut]
      split_ifs <;> omega
  · intro x y _
    rw [abs_le]
    unfold signed test
    split_ifs <;> omega

theorem paid_edge (es : List Opening.Edge) (t : ℕ) :
    |(es.map (fun e => test t e.left+test t e.right)).sum -
      2*before (2*t) (es.map Opening.Edge.payment)| ≤ (numCuts t es:ℤ)+2*numSpecial es := by
  have e (xs : List ℕ) :
      (xs.map (fun i => 2*test (2*t) i)).sum = 2*(before (2*t) xs:ℤ) := by
    rw [← test_before]
    induction xs with
    | nil => simp
    | cons i xs ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,mul_add]
  rw [← e]
  apply edge_sum
  · intro x y _
    rw [abs_le]
    unfold test cut
    split_ifs <;> omega
  · intro x y _
    rw [abs_le]
    unfold test
    split_ifs <;> omega

theorem late_counts (deg : Degree I s px py pm es) (hm : 3 ≤ m)
    (spl : splitLists px py es) (few : pm.length ≤ 3*m)
    (num : numSpecial es ≤ m) (small : numCuts t es ≤ 180*m) :
    |(before t px:ℤ)-before t py| +
      |(before (2*t) (es.map Opening.Edge.payment):ℤ)-before t px-before t py| ≤ 200*(m:ℤ) := by
  have bound (i : ℕ) : |test t i| ≤ 1 := by rw [abs_le]; unfold test; split <;> omega
  have signedBound (i : ℕ) : |signed px t i| ≤ 1 := by
    unfold signed
    split <;> simpa only [abs_neg] using bound i
  have b := deg.small hm _ bound
  have a := deg.small hm _ signedBound
  obtain ⟨sx,sy⟩ := signed_before t spl.1
  unfold Opening.balance at a b
  rw [sx,sy] at a
  rw [test_before,test_before] at b
  have := mark_count few _ bound
  have := mark_count few _ signedBound
  have := paid_edge es t
  have := signed_edge spl t
  simp only [abs_le] at *
  rw [show 200*(m:ℤ) = 100*m+100*m by ring]
  apply add_le_add <;> rw [abs_le] <;> omega

#print axioms late_counts

end Cut.Join.Grid.Width
