import Cut.WidthGrid
import Cut.Prepare

/-!
The geometric width on the initial part of the outer strip. All
inequalities refer to the unrounded squared width on the free lists.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening

variable {m K J B E h g N W a t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {c : Principal m → ℕ}

theorem absorb {u D A S C H M : ℕ}
    (hh : 4194304*u ≤ H) (h₁ : H ≤ M) (h₂ : M ≤ 4*H)
    (earn : a*a ≤ 524288*(u*D) + 262144*(u*u))
    (loss : 2097152*(u*A) ≤ a*a)
    (lo : D+C ≤ S+A) (hi : u*S ≤ u*C + 2*(a*a))
    {z : ℤ} {r : ℕ} (hr : r ≤ a) (eq : z = (M:ℤ)+S-C-r) :
    1048576*(u:ℤ)*H+(a:ℤ)*a ≤ 2097152*(u:ℤ)*z ∧
    (u:ℤ)*z ≤ 4*((u:ℤ)*H+(a:ℤ)*a) := by
  have ht : 2097152*(u*a) ≤ a*a + 1099511627776*(u*u) := by
    nlinarith only [sq_nonneg ((a:ℤ) - 1048576*u)]
  have hhu := Nat.mul_le_mul_left u hh
  have hu₁ := Nat.mul_le_mul_left u h₁
  have hu₂ := Nat.mul_le_mul_left u h₂
  have hr' := Nat.mul_le_mul_left u hr
  have h₃ := Nat.mul_le_mul_left u lo
  rw [Nat.mul_add,Nat.mul_add] at h₃
  rw [Nat.mul_left_comm u 4194304] at hhu
  rw [Nat.mul_left_comm u 4] at hu₂
  have a₁ : 1048576*(u*H)+a*a+2097152*(u*C+u*r) ≤ 2097152*(u*M+u*S) := by omega
  have a₂ : u*M+u*S ≤ 4*(u*H+a*a)+(u*C+u*r) := by omega
  have e₁ : (↑(1048576*(u*H)+a*a+2097152*(u*C+u*r) : ℕ) : ℤ) ≤ ↑(2097152*(u*M+u*S) : ℕ) :=
    Int.ofNat_le.mpr a₁
  have e₂ : (↑(u*M+u*S : ℕ) : ℤ) ≤ ↑(4*(u*H+a*a)+(u*C+u*r) : ℕ) := Int.ofNat_le.mpr a₂
  push_cast at e₁ e₂
  rw [eq]
  constructor <;> linarith only [e₁,e₂]

theorem Control.width (hc : Control I W a c) (hw : 12582912 ≤ W)
    (hb : 0 < B) (hh : 2048*B ≤ h) (ha : a ≤ 32*(B*B)*m)
    {z : ℤ} {r M : ℕ} (hr : r ≤ a) (h₁ : h*h ≤ M) (h₂ : M ≤ 4*(h*h))
    (eq : z = (M:ℤ)+spans I a-(∑ x ∈ I.children false, c x : ℕ)-r) :
    1048576*↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a ≤ 2097152*↑(B*B:ℕ)*z ∧
    ↑(B*B:ℕ)*z ≤ 4*(↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a) := by
  have hu := Nat.mul_pos hb hb
  have high : 4194304*(B*B) ≤ h*h :=
    (show 4194304*(B*B) = (2048*B)*(2048*B) by ring).le.trans (Nat.mul_le_mul hh hh)
  have earn : a*a ≤ 524288*(B*B*earned I a) + 262144*(B*B*(B*B)) := by
    by_cases large : 512*(B*B) ≤ a
    · have h' := (I.partialSpan a large ha).trans
        (Nat.mul_le_mul_left _ (credit I a))
      rw [Nat.mul_assoc 524288] at h'
      omega
    · have h' := Nat.le_of_not_ge large
      have h'' := Nat.mul_le_mul h' h'
      rw [show 512*(B*B)*(512*(B*B)) = 262144*(B*B*(B*B)) by ring] at h''
      omega
  have le := (Nat.mul_le_mul_right _ hw).trans (pay I hu a W)
  exact absorb high h₁ h₂ earn (A := losses I W a) (by omega) hc.low (hc.high hu) hr eq

noncomputable def arcs (I : Initial L p K J B E h g N) (s : Bool) :=
  (I.children s).toList.map (fun x => (I.rank s (I.parent x), I.rank s x))

variable {px py pm : List ℕ} {es : List Opening.Edge}

def Degree (I : Initial L p K J B E h g N) (s : Bool) (px py pm : List ℕ)
    (es : List Opening.Edge) :=
  ∀ f : ℕ → ℤ, Opening.balance f px py pm es = f (I.base s) +
    ∑ x ∈ I.children s, (f (I.rank s x)-f (I.rank s (I.parent x)))

theorem rooted {s : Bool} {extra : List ℕ}
    (h : Opening.Rooting px py pm es (I.base s) (arcs I s) extra) :
    Degree I s px py pm es := by
  intro f
  rw [h.balance,arcs,List.map_map]
  simp only [Function.comp_def,Finset.sum_map_toList]

theorem measured (pm : List ℕ) (t : ℕ) (px py : List ℕ) (es : List Opening.Edge) :
    Prepare.measured px py es t = t - Opening.balance (cap t) px py pm es - capped t pm -
      (es.map (Opening.Edge.straddle t)).sum + (es.map (Opening.Edge.refund t)).sum := by
  rw [Prepare.measured,Opening.Edge.straddle_sum]
  unfold Opening.balance Opening.Edge.incidence capped
  omega

theorem Degree.early (h : Degree I false px py pm es) (t : ℕ) :
    (t:ℤ) - Opening.balance (cap t) px py pm es =
      (min I.origin t : ℕ) + (spans I (t-I.origin) : ℤ) := by
  have term (x) (hx : x ∈ I.children false) :
      cap t (I.rank false x)-cap t (I.rank false (I.parent x)) =
        -(gain (t-I.origin) (I.outerCoord (I.parent x)) (I.outerCoord x) : ℤ) := by
    have le : I.outerCoord (I.parent x)+B*B ≤ I.outerCoord x :=
      I.spaced.order _ (I.mem_children.mp hx).2
    change cap t (I.origin+I.outerCoord x)-cap t (I.origin+I.outerCoord (I.parent x)) = _
    unfold cap gain
    omega
  rw [h,Finset.sum_congr rfl term,sum_neg_distrib,spans,Nat.cast_sum]
  have e : I.base false = I.origin := rfl
  rw [e]
  unfold cap
  omega

#print axioms Control.width
#print axioms rooted
#print axioms Degree.early

theorem capped_none (h : ∀ i ∈ pm, t ≤ i) : capped t pm = 0 := by
  induction pm with
  | nil => rfl
  | cons i pm ih =>
    rw [capped,List.map_cons,List.sum_cons,cap,Nat.sub_eq_zero_of_le (h _ (List.mem_cons_self ..)),
      Nat.cast_zero,zero_add]
    exact ih fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem refund_none (h : ∀ e ∈ es, e.correction = 0) (t : ℕ) :
    (es.map (Opening.Edge.refund t)).sum = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have eq : e.indexSum = e.payment := by rw [e.formal,he,Nat.add_zero]
    rw [List.map_cons,List.sum_cons,Opening.Edge.refund,eq,sub_self,zero_add]
    exact ih fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem early_width (deg : Degree I false px py pm es)
    (free : ∀ i ∈ pm, I.origin+32*(B*B)*m ≤ i) (cross : ∀ e ∈ es, e.correction = 0)
    (hw : 12582912 ≤ W) (hb : 0 < B) (hh : 2048*B ≤ h)
    (ht : h*h ≤ t) (hu : t ≤ I.origin+32*(B*B)*m)
    (hc : Control I W (t-I.origin) c) {r : ℕ} (hr : r ≤ t-I.origin)
    (he : (es.map (Opening.Edge.straddle t)).sum =
      ↑(∑ x ∈ I.children false, c x : ℕ) + (r:ℤ)) :
    let a := t-I.origin
    let z := Prepare.measured px py es t
    1048576*↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a ≤ 2097152*↑(B*B:ℕ)*z ∧
    ↑(B*B:ℕ)*z ≤ 4*(↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a) := by
  have high : 2048 ≤ h := (Nat.le_mul_of_pos_right _ hb).trans hh
  have b := Nat.mul_le_mul_right h high
  have lo : h*h ≤ min I.origin t := by unfold Initial.origin; omega
  have hi : min I.origin t ≤ 4*(h*h) := by
    have := I.translated
    unfold Initial.origin
    omega
  apply hc.width hw hb hh (by omega) hr lo hi
  rw [measured pm,deg.early,capped_none (fun i hi => hu.trans (free i hi)),refund_none cross,he]
  omega

#print axioms early_width

end Cut.Join.Grid.Width
