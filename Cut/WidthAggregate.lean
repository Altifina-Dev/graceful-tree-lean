import Cut.WidthChain

/-!
The actual list of paid edges has the early prices from the outer
grid plus a bounded contribution from the later runs. For a cut
before the anchors the second contribution vanishes.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q D t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    {d : I.Placement W Q} {f : Price}

theorem Within.map_sum {α : Type*} (xs : List α) (v b : α → ℕ)
    (each : ∀ i ∈ xs, Within D (v i) (b i)) :
    Within (xs.length*D) (xs.map v).sum (xs.map b).sum := by
  induction xs with
  | nil => simp [Within]
  | cons i xs ih =>
    obtain ⟨hl,ht⟩ := List.forall_mem_cons.mp each
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      Nat.add_comm (xs.length*D)]
    exact hl.add (ih ht)

theorem bill_sum (d : I.Placement W Q) (s : Bool) (f : Price) :
    (∑ i, billOuter d s f i) = if s then 0 else startOuter I W Q d.u d.v f := by
  cases s
  · rw [← add_sum_erase _ _ (mem_univ I.cut)]
    have eq : I.outerSet = (univ.erase I.cut).filter (fun i => I.side (I.kid i) = false) := by
      ext i
      simp [Initial.outerSet,Initial.outerEdge]
    simp only [startOuter,eq,Bool.false_eq_true,if_false]
    conv => rhs; rw [sum_filter,add_comm]
    apply congrArg₂ (· + ·)
    · simp [billOuter]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [billOuter,(mem_erase.mp hi).1]
  · simp [billOuter]

variable (pr : Priced d s f D)
include pr

theorem Priced.fees :
    Within (40*(m*D)) (if s then 0 else startOuter I W Q d.u d.v f) (fee s f d.steps) := by
  have one := Within.map_sum I.short (billOuter d s f) (fun i => fee s f (d.directed i)) pr.small
  have two := Within.map_sum (List.range I.n) (fun j => billOuter d s f (I.name j))
    (fun j => fee s f (d.twigSteps j false ++ d.twigSteps j true))
    (D := 16*D) (fun _ hj => pr.long (List.mem_range.mp hj))
  have three := Within.map_sum I.extras (fun _ => 0) (fun i => fee s f (d.auxSteps i))
    (D := 17*D) (fun _ hi => ⟨Nat.zero_le _,(pr.aux hi).trans (Nat.le_add_left _ _)⟩)
  have e : (I.extras.map (fun _ => (0:ℕ))).sum = 0 := by
    generalize I.extras = xs
    induction xs <;> simp [*]
  rw [e] at three
  have hs := one.add (two.add three)
  rw [Nat.add_zero,sum_split I (billOuter d s f),bill_sum] at hs
  have num := I.selected.split.length_eq
  rw [List.length_append,List.length_map,List.length_range,List.length_finRange] at num
  have nex : I.extras.length ≤ m := by
    rw [Initial.extras,length_toList]
    exact (card_filter_le _ _).trans (by simp)
  have bound : I.short.length*(6*D) + ((List.range I.n).length*(16*D)+I.extras.length*(17*D)) ≤
      40*(m*D) := by
    rw [List.length_range]
    have h₁ := Nat.mul_le_mul_right D num.le
    have h₂ := Nat.mul_le_mul_right D nex
    linarith only [h₁,h₂,Nat.zero_le (I.short.length*D),Nat.zero_le (m*D)]
  rw [Initial.Placement.steps,fee_add,fee_add]
  unfold fee at hs ⊢
  rw [flat_sum,flat_sum,flat_sum]
  exact ⟨hs.1,hs.2.trans (Nat.add_le_add_left bound _)⟩

theorem Priced.paid (legal : ∀ e ∈ d.steps, Legal I.u e) :
    Within (40*(m*D)) (if s then 0 else startOuter I W Q d.u d.v f)
      (((d.used s).edges.map (fun e => f e.left e.right)).sum) := by
  simp only [Initial.Placement.used]
  rw [paid_fee s pr.sym legal]
  exact pr.fees

#print axioms Priced.fees
#print axioms Priced.paid

omit pr

theorem cast_price (t : ℕ) (xs : List Opening.Edge) :
    (xs.map (Opening.Edge.straddle t)).sum =
      ↑((xs.map (fun e => charge t e.left e.right)).sum) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,ih]
    rfl

variable (ha : PathsAt d)
include ha

theorem PathsAt.cuts_bound (t : ℕ) (s : Bool) : numCuts t (d.used s).edges ≤ 180*m := by
  have he := ((priced_cuts d s t).paid ha.legal).2
  have bound := outer_cuts d.parameters d.anchors t
  change ((d.used s).edges.map (fun e => cut t e.left e.right)).sum ≤ _
  split at he <;> omega

theorem PathsAt.late_bound (h₀ : s = false → I.top ≤ t) :
    ((d.used s).edges.map (Opening.Edge.straddle t)).sum ≤ 1000*((m:ℤ)*scale J h B m) := by
  have he := ((priced_loss d s t).paid ha.legal).2
  rw [cast_price]
  have lt : (if s then 0 else startOuter I W Q d.u d.v (charge t)) ≤ 3*(m*scale J h B m) := by
    cases s
    · exact outer_late d.parameters d.anchors (h₀ rfl)
    · exact Nat.zero_le _
  exact_mod_cast he.trans (show (if s then 0 else startOuter I W Q d.u d.v (charge t)) +
    40*(m*scale J h B m) ≤ 1000*(m*scale J h B m) by omega)

theorem PathsAt.early_bound (hu : t ≤ I.top) :
    ∃ r ≤ t-I.origin, ((d.used false).edges.map (Opening.Edge.straddle t)).sum =
      ↑(∑ x ∈ I.children false, I.earlyLoss W Q d.u d.v t x : ℕ) + (r:ℤ) := by
  obtain ⟨h₁,h₂⟩ := (priced_zero d hu).paid ha.legal
  simp only [Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero,outer_charge] at h₁ h₂
  refine ⟨charge t I.origin (d.v ((I.cut,false),1)),?_,?_⟩
  · have := (d.anchors.band _ (I.mem_anchors.mpr (Or.inl rfl))).1
    unfold charge
    omega
  · rw [cast_price,← Nat.cast_add]
    exact congrArg Nat.cast (Nat.le_antisymm h₂ h₁)

#print axioms PathsAt.cuts_bound
#print axioms PathsAt.late_bound
#print axioms PathsAt.early_bound

end Cut.Join.Grid.Width
