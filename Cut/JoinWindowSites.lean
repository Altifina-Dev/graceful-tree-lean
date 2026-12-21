import Cut.JoinWindows

/-!
Applying finite placement before the anchors. Count at most 2Q
new vertices per occupied unit of the grid. Truncate the principal
positions and the unit sums to the part that can interfere.
-/

namespace Cut.Join.Grid.Sites

open Finset

variable {α : Type*} {p : Sites α} {S : Finset α} {x : α} {r : α → ℕ}
    {q j i : α → ℕ} {P d L Q : ℕ}

def clip (a b : ℕ) (xs : List ℕ) := xs.filter (fun t => t ≤ a+b)

theorem clip_count {xs : List ℕ} {a b : ℕ} (h : xs.Pairwise (separated d))
    (hd : 0 < d) (lo : ∀ t ∈ xs, a ≤ t) :
    d*(clip a b xs).length ≤ b+d := by
  apply packed (h.filter _) hd (a := a)
  intro x hx
  obtain ⟨hx,lt⟩ := List.mem_filter.mp hx
  exact ⟨lo _ hx,of_decide_eq_true lt⟩

theorem clip_or {xs : List ℕ} {a b t g x : ℕ} (ht : t ∈ xs) (le : x+g ≤ a+b) :
    t ∈ clip a b xs ∨ separated g x t := by
  by_cases h : t ≤ a+b
  · exact Or.inl (List.mem_filter.mpr ⟨ht,decide_eq_true h⟩)
  · exact Or.inr (Or.inl (by omega))

def needed (L Q g : ℕ) := 4*L*Q*(6*g*(4*L+12+12*Q)+1)

theorem room_stride {g t a : ℕ} (hl : 0 < L) (hq : 0 < Q) (hd : 0 < d)
    (hu : needed L Q g ≤ d) (small : d ≤ t)
    (size : d*a ≤ (4*L+12+12*Q)*t) :
    2*g*(3*a) < stride L Q t := by
  apply (Nat.le_div_iff_mul_le (show 0 < 4*L*Q by exact Nat.mul_pos (Nat.mul_pos (by decide) hl) hq)).mpr
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = (4*L*Q)*(6*g*(d*a)+d) := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ (4*L*Q)*(6*g*((4*L+12+12*Q)*t)+t) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ size) small)
    _ = needed L Q g*t := by unfold needed; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hu

structure Windows (p : Sites α) (q j i : α → ℕ) (P d L Q : ℕ) : Prop where
  schedule : Schedule p
  lower : ∀ x ∈ p.work, p.lo x = windowStart P L Q (q x) (j x) (i x)
  upper : ∀ x ∈ p.work, p.hi x = p.lo x + stride L Q (q x)
  stage : ∀ x ∈ p.work, ∀ y ∈ p.work, p.stage y ≤ p.stage x → q y ≤ q x
  initial : ∀ x ∈ p.work, ∀ y ∈ p.prev x, y ∉ p.work → p.base y ≤ P+q x
  large : needed L Q p.g ≤ d
  pos : 0 < d
  gap : p.g ≤ d
  unit : 0 < L
  small : ∀ x ∈ p.work, d ≤ q x
  width : ∀ x ∈ p.work, i x < Q
  last : ∀ x ∈ p.work, j x ≤ L*L
  capacity : ∀ a, (p.work.filter (fun y => q y/d = a)).card ≤ 2*Q
  ordered : ∀ b, (p.used b).Pairwise (separated d)
  least : ∀ b, ∀ t ∈ p.used b, (if b then 2*P else P) ≤ t

namespace Windows

variable (w : Windows p q j i P d L Q)
include w

theorem count (sub : S ⊆ p.work) (hx : x ∈ p.work) (le : ∀ y ∈ S, q y ≤ q x) :
    d*S.card ≤ 4*Q*q x := by
  classical
  let I := range (q x/d+1)
  let part := fun a => p.work.filter (fun y => q y/d = a)
  have contained : S ⊆ I.biUnion part := by
    intro y hy
    exact mem_biUnion.mpr ⟨q y/d,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le y hy))),
      mem_filter.mpr ⟨sub hy,rfl⟩⟩
  have cap : S.card ≤ I.card*(2*Q) := by
    calc
      _ ≤ _ := card_le_card contained
      _ ≤ ∑ a ∈ I, (part a).card := card_biUnion_le
      _ ≤ I.card • (2*Q) := sum_le_card_nsmul I _ _ (fun a _ => w.capacity a)
      _ = _ := smul_eq_mul ..
  have hc : d*I.card ≤ 2*q x := by
    rw [card_range,Nat.mul_succ]
    have := Nat.mul_div_le (q x) d
    have := w.small x hx
    omega
  calc
    _ ≤ _ := Nat.mul_le_mul_left d cap
    _ = d*I.card * (2*Q) := (Nat.mul_assoc ..).symm
    _ ≤ 2*q x * (2*Q) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

theorem location (hx : x ∈ p.work) {a : ℕ} (ha : p.inside x a) :
    P ≤ a ∧ inWindow L (q x) (j x) (a-P) := by
  unfold inside at ha
  rw [w.upper x hx,w.lower x hx] at ha
  exact subinterval w.unit (w.width x hx) ha.1 ha.2

theorem bounded (hx : x ∈ p.work) {a : ℕ} (ha : p.inside x a) :
    a ≤ P+(L+2)*q x := by
  have := (w.location hx ha).2.bounded w.unit (w.last x hx)
  omega

theorem prior (hx : x ∈ p.work) (prev : ∀ y ∈ p.prev x, y ∈ p.work → y ∈ S)
    (h : Valid p S r) {y : α} (hy : y ∈ p.prev x) : r y ≤ P+(L+2)*q x := by
  by_cases hw : y ∈ p.work
  · have := w.stage x hx y hw (w.schedule.earlier _ hx _ hy hw).le
    exact (w.bounded hw (h.window y (prev y hy hw))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _)
  · rw [h.fixed _ hw]
    exact (w.initial _ hx _ hy hw).trans
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _)

#print axioms count
#print axioms prior

theorem supplied : Supplied p := by
  intro x hx S sub _ earlier prev _ r h
  let t := (2*L+5)*q x
  let bad := clip P t (p.used false) ++ clip (2*P) t (p.used true) ++ records p S r
  have size : d*bad.length ≤ (4*L+12+12*Q)*q x := by
    have a := clip_count (a := P) (b := t) (w.ordered false) w.pos (w.least false)
    have b := clip_count (a := 2*P) (b := t) (w.ordered true) w.pos (w.least true)
    have c := w.count sub hx (fun y hy => w.stage x hx y (sub hy) (earlier y hy))
    have e := Nat.mul_le_mul_left d (records_count (r := r) w.schedule sub)
    rw [show d*(3*S.card) = 3*(d*S.card) by ring] at e
    rw [List.length_append,List.length_append,Nat.mul_add,Nat.mul_add]
    have h₀ : (4*L+12+12*Q)*q x = 2*t+2*q x+3*(4*Q*q x) := by unfold t; ring
    rw [h₀]
    have := w.small _ hx
    omega
  refine ⟨bad,?_,?_,?_⟩
  · rw [w.upper x hx]
    have hq := w.width x hx
    exact Nat.add_lt_add_left (room_stride w.unit (by omega) w.pos w.large (w.small x hx) size) _
  · intro a ha u hu z hz
    have hb := w.bounded hx ha
    have hg := w.gap.trans (w.small x hx)
    have ht : t = 2*((L+2)*q x)+q x := by unfold t; ring
    cases u with
    | none =>
      have le : a+p.g ≤ P+t := by omega
      exact (clip_or hz le).imp (fun hm => List.mem_append_left _ (List.mem_append_left _ hm)) id
    | some y =>
      have := w.prior hx prev h (mem_some.mp hu)
      have le : a+r y+p.g ≤ 2*P+t := by omega
      exact (clip_or hz le).imp (fun hm => List.mem_append_left _ (List.mem_append_right _ hm)) id
  · intro a ha u hu y hy v hv e
    exact Or.inl (List.mem_append_right _ (mem_records hy hv))

theorem assign : ∃ r, Valid p p.work r := place w.schedule w.supplied

#print axioms supplied
#print axioms assign

end Windows

end Cut.Join.Grid.Sites
