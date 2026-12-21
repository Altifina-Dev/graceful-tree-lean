import Cut.MixWeightAtoms

/-!
Each deal counts the mobile neighbors on both sides of one trade
and records whether each site contact is present. The ideal gain
uses the exact cumulative formulas. The actual gain uses integer
distances and has a uniform error per mobile edge.
-/

noncomputable section
namespace Cut.MixWeight

structure Deal where
  trade : Trade
  first : ℕ
  second : ℕ
  contact : Bool
  other : Bool

namespace Deal

def contacts (D : Deal) (H k : ℤ) :=
  let step := below H (D.trade.rank H true) k - below H (D.trade.rank H false) k
  (if D.contact then step else 0) - (if D.other then step else 0)

def change (D : Deal) (u v z : ℝ) :=
  D.first * (z-u) + D.second * (z-v)

def ideal (D : Deal) (H k : ℤ) :=
  D.change (below H (fold H (D.trade.oldCode false)) k)
    (below H (fold H (D.trade.oldCode true)) k)
    (below H (fold H D.trade.newCode) k) + D.contacts H k

def gain (D : Deal) (H k : ℤ) :=
  D.change (below H (D.trade.before H false) k) (below H (D.trade.before H true) k)
    (below H (D.trade.after H) k) + D.contacts H k

def charge (D : Deal) : ℝ := 16 * (D.first + D.second : ℝ)

theorem gain_error (D : Deal) {H : ℤ} (h : 0 < H) (k : ℤ) :
    |D.gain H k - D.ideal H k| ≤ D.charge / H := by
  have x := cdf_error (D.trade.old_code false) h k (fun n => D.trade.old_close H n false)
  have y := cdf_error (D.trade.old_code true) h k (fun n => D.trade.old_close H n true)
  have z := cdf_error D.trade.new_code h k (D.trade.new_close H)
  let u := below H (D.trade.before H false) k - below H (fold H (D.trade.oldCode false)) k
  let v := below H (D.trade.before H true) k - below H (fold H (D.trade.oldCode true)) k
  let w := below H (D.trade.after H) k - below H (fold H D.trade.newCode) k
  have hx : |w-u| ≤ 16/(H : ℝ) := by
    apply (abs_sub _ _).trans
    exact (add_le_add z x).trans (le_of_eq (by ring))
  have hy : |w-v| ≤ 16/(H : ℝ) := by
    apply (abs_sub _ _).trans
    exact (add_le_add z y).trans (le_of_eq (by ring))
  have eq : D.gain H k - D.ideal H k = D.first * (w-u) + D.second * (w-v) := by
    unfold gain ideal change u v w
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ D.first by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ D.second by positivity)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg D.first))
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg D.second))).trans
  exact le_of_eq (by unfold charge; ring)

end Deal

inductive Case
  | forest (d : ℕ)
  | path
  | copy (d : ℕ)

namespace Case

def Valid : Case → Prop
  | forest d => 3 ≤ d
  | path => True
  | copy d => 1 ≤ d

def I : Case → Deal
  | forest d => ⟨.v,d,1,false,false⟩
  | path => ⟨.u,2,0,false,true⟩
  | copy _ => ⟨.v,1,1,false,false⟩

def II : Case → Deal
  | forest d => ⟨.u,d,1,false,false⟩
  | path => ⟨.bar,0,2,true,false⟩
  | copy d => ⟨.bar,d,1,true,false⟩

def a : Case → ℝ
  | forest d => d+1
  | path => 3
  | copy _ => 2

def b : Case → ℝ
  | forest d => d+9
  | path => 7
  | copy _ => 10

def c : Case → ℝ
  | forest _ => -1
  | path => -3
  | copy _ => -2

def e : Case → ℝ
  | forest d => d+1
  | path => 11
  | copy d => d+10

def det : Case → ℝ
  | forest d => (d : ℝ)^2+d-8
  | path => 12
  | copy d => 2*d

theorem determinant (T : Case) : T.a*T.e + T.b*T.c = T.det := by
  cases T <;> simp only [a,b,c,e,det] <;> ring

theorem positive {T : Case} (v : T.Valid) : 0 < T.det := by
  cases T with
  | forest d =>
    have : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d from v)
    simp only [det]
    nlinarith
  | path => norm_num [det]
  | copy d =>
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from v)
    simp only [det]
    linarith

theorem coeff (T : Case) : 0 < T.e ∧ 0 < T.b := by
  cases T <;> simp only [e,b] <;> constructor <;> positivity

variable {H k : ℤ}

theorem first (T : Case) (p : Test H k) :
    T.I.ideal H k = T.a * F H k - T.b * (G H k/9) := by
  cases T <;>
    simp only [I,Deal.ideal,Deal.change,Deal.contacts,a,b,Trade.oldCode,Trade.newCode,
      fold_three p,fold_four p,fold_six p,fold_twelve p,Trade.contact_u p,
      Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] <;> ring

theorem second (T : Case) (p : Test H k) :
    T.II.ideal H k = T.c * F H k + T.e * (G H k/9) := by
  cases T <;>
    simp only [II,Deal.ideal,Deal.change,Deal.contacts,c,e,Trade.oldCode,Trade.newCode,
      fold_three p,fold_four p,fold_six p,Trade.contact_bar p,
      Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] <;> ring

theorem cancellation (T : Case) (p : Test H k) :
    T.e * T.I.ideal H k + T.b * T.II.ideal H k = T.det * F H k := by
  rw [first T p,second T p,← determinant]
  ring

#print axioms positive
#print axioms cancellation
#print axioms Deal.gain_error

end Case
end Cut.MixWeight
