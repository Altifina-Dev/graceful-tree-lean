import Cut.WidthEarly

/-!
Past the outer anchors, and throughout the inner opening, compare the
width with the adjusted principal moment. The corrections of the
exceptional edges are included even when their ends have not appeared.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening

variable {m K J B E h g N W a t D : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {px py pm : List ℕ} {es : List Opening.Edge}
    {s : Bool}

theorem weight_eq (px py pm : List ℕ) (es : List Opening.Edge) :
    Opening.weight px py pm es = Opening.balance (fun i => (i:ℤ)) px py pm es := by
  have cast (xs : List ℕ) : (xs.map (fun i : ℕ => (i:ℤ))).sum = (xs.sum:ℤ) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,Nat.cast_add]
  have e := cast (es.map Opening.Edge.indexSum)
  simp only [List.map_map,Function.comp_def,Opening.Edge.indexSum,Nat.cast_add] at e
  unfold Opening.weight Opening.balance
  rw [cast,cast,cast,e]

theorem children_count (I : Initial L p K J B E h g N) (s : Bool) (hm : 3 ≤ m) :
    (I.children s).card ≤ 2*m := by
  have := card_le_univ (I.children s)
  rw [Fintype.card_option,Fintype.card_fin] at this
  omega

theorem Degree.over (deg : Degree I s px py pm es) (hm : 3 ≤ m)
    (top : ∀ x, I.rank s x ≤ t+D) :
    0 ≤ Opening.weight px py pm es - (t - Opening.balance (cap t) px py pm es) ∧
    Opening.weight px py pm es - (t - Opening.balance (cap t) px py pm es) ≤
      3*((m:ℤ)*D) := by
  let w := fun x => (I.rank s x:ℤ)-I.rank s (I.parent x) +
    (cap t (I.rank s x)-cap t (I.rank s (I.parent x)))
  have bounds (x) (hx : x ∈ I.children s) : 0 ≤ w x ∧ w x ≤ D := by
    have le := (I.ordered s).order x (I.mem_children.mp hx).2
    have := top x
    unfold w cap Initial.rank at *
    omega
  have lo : 0 ≤ ∑ x ∈ I.children s, w x := Finset.sum_nonneg fun x hx => (bounds x hx).1
  have hi : ∑ x ∈ I.children s, w x ≤ ∑ _ ∈ I.children s, (D:ℤ) :=
    Finset.sum_le_sum fun x hx => (bounds _ hx).2
  rw [sum_const,nsmul_eq_mul] at hi
  have num : ((I.children s).card:ℤ) ≤ 2*m := by exact_mod_cast children_count I s hm
  have high := hi.trans (mul_le_mul_of_nonneg_right num (Int.natCast_nonneg _))
  have base : I.base s ≤ t+D := (Nat.le_add_right _ _).trans (top none)
  have last : 0 ≤ (I.base s:ℤ) + cap t (I.base s) - t ∧
      (I.base s:ℤ) + cap t (I.base s) - t ≤ D := by unfold cap; omega
  have size := Nat.le_mul_of_pos_left D (show 0 < m by omega)
  have size' : (D:ℤ) ≤ (m:ℤ)*D := by exact_mod_cast size
  rw [weight_eq,deg,deg]
  unfold w at lo high
  rw [sum_add_distrib] at lo high
  constructor <;> linarith only [lo,high,last.1,last.2,size']

theorem mark_cap (few : pm.length ≤ 3*m) (lag : ∀ y ∈ pm, t ≤ y+D) :
    0 ≤ capped t pm ∧ capped t pm ≤ 3*((m:ℤ)*D) := by
  have aux (xs : List ℕ) (h : ∀ y ∈ xs, t ≤ y+D) :
      0 ≤ capped t xs ∧ capped t xs ≤ xs.length * (D:ℤ) := by
    induction xs with
    | nil => simp [capped]
    | cons y ys ih =>
      have := h y (List.mem_cons_self ..)
      have := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      unfold capped at *
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,cap]
      omega
  obtain ⟨hl,hh⟩ := aux pm lag
  have h : (pm.length:ℤ) ≤ 3*m := by exact_mod_cast few
  exact ⟨hl,hh.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by omega))⟩

def special : Opening.Edge → ℕ
  | .cross _ _ => 0
  | .exception _ _ => 1

def numSpecial (es : List Opening.Edge) := (es.map special).sum

theorem refund_gap (few : numSpecial es ≤ m) (endpoints : ∀ p j,
    Opening.Edge.exception p j ∈ es → p+j+1 ≤ t+D) :
    let diff := ((es.map Opening.Edge.correction).sum:ℤ) -
      (es.map (Opening.Edge.refund t)).sum
    0 ≤ diff ∧ diff ≤ 2*((m:ℤ)*D) := by
  have aux (xs : List Opening.Edge) (h : ∀ p j,
      Opening.Edge.exception p j ∈ xs → p+j+1 ≤ t+D) :
      let d := ((xs.map Opening.Edge.correction).sum:ℤ) -
        (xs.map (Opening.Edge.refund t)).sum
      0 ≤ d ∧ d ≤ numSpecial xs * (2*(D:ℤ)) := by
    induction xs with
    | nil => simp [numSpecial]
    | cons e xs ih =>
      have ih' := ih (fun p j hx => h p j (List.mem_cons_of_mem e hx))
      simp only [numSpecial,List.map_cons,List.sum_cons,Nat.cast_add] at ih' ⊢
      rw [add_mul]
      cases e with
      | cross p q =>
        rw [Opening.Edge.crossing_refund,Opening.Edge.correction,special,Nat.cast_zero,zero_mul]
        omega
      | exception p j =>
        have := h p j (List.mem_cons_self ..)
        rw [Opening.Edge.exception_refund,Opening.Edge.correction,special,Nat.cast_one,one_mul]
        unfold cap
        omega
  obtain ⟨hl,hh⟩ := aux es endpoints
  have h : (numSpecial es:ℤ) ≤ m := by omega
  exact ⟨hl,hh.trans ((mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(D:ℤ) by omega)).trans_eq
    (by ring))⟩

#print axioms Degree.over
#print axioms mark_cap
#print axioms refund_gap

theorem Degree.moment_eq (deg : Degree I s px py pm es) :
    Opening.weight px py pm es = moment I.side I.parent s (I.rank s) := by
  obtain ⟨x,hx,hx',he⟩ := one_root I.roots I.selected.toDivision s
  have eq : I.rank s x = I.base s := by
    rw [Initial.rank,(I.ordered s).zero _ hx',Nat.add_zero]
  rw [weight_eq,deg,child_moment I.roots,← add_sum_erase _ _ hx,eq,he]
  simp only [Initial.children,Initial.nodes,he,sum_sub_distrib]
  ring

theorem late_width (deg : Degree I s px py pm es) (hm : 3 ≤ m)
    (bounds : I.k ≤ D) (small : m ≤ D)
    (top : ∀ x, I.rank s x ≤ t+D) (few : pm.length ≤ 3*m)
    (marks : ∀ y ∈ pm, t ≤ y+D)
    (num : numSpecial es ≤ m) (exc : ∀ p j,
      Opening.Edge.exception p j ∈ es → p+j+1 ≤ t+D)
    (exactSum : 2*(moment I.side I.parent s (I.rank s) + (es.map Opening.Edge.correction).sum) =
      2*(I.k:ℤ)*(I.k-1)+imbalance I.side I.color I.parent s *
        (imbalance I.side I.color I.parent s-1))
    (chargeSum : (es.map (Opening.Edge.straddle t)).sum ≤ 1000*((m:ℤ)*D)) :
    |Prepare.measured px py es t - (I.k:ℤ)*I.k| ≤ 1024*((m:ℤ)*D) := by
  have charged : 0 ≤ (es.map (Opening.Edge.straddle t)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
    unfold Opening.Edge.straddle
    omega
  obtain ⟨hl,hu⟩ := deg.over hm top
  obtain ⟨ml,mu⟩ := mark_cap few marks
  obtain ⟨el,eu⟩ := refund_gap num exc
  obtain ⟨lb,ub⟩ := imbalance_bound I.side I.color I.parent s
  obtain ⟨d,hd,le⟩ := triangular hm lb ub
  have lt := Nat.mul_le_mul_left m small
  have big := Nat.le_mul_of_pos_left D (show 0 < m by omega)
  have bd : (I.k:ℤ) ≤ m*(D:ℤ) := by exact_mod_cast bounds.trans big
  have ld : (d:ℤ) ≤ 4*((m:ℤ)*D) := by
    rw [Nat.mul_assoc] at le
    exact_mod_cast le.trans (Nat.mul_le_mul_left _ lt)
  rw [← deg.moment_eq,← hd] at exactSum
  rw [measured pm,abs_le]
  constructor <;> linarith only [charged,chargeSum,hl,hu,ml,mu,el,eu,bd,ld,exactSum,
    Int.natCast_nonneg I.k,Int.natCast_nonneg d]

#print axioms Degree.moment_eq
#print axioms late_width

end Cut.Join.Grid.Width
