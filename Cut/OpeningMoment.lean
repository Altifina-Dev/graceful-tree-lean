import Cut.LayerLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The endpoint moment and width identities of Section 7. A partial forest
is recorded by its two position lists, its marked X ranks and its edges.
In the inner opening a payment is one less than the actual difference.
-/

namespace Cut.Opening
open List Exchange

/-- An exception with lower index p and length j+1 pays j. -/
inductive Edge where
  | cross (p q : ℕ)
  | exception (p j : ℕ)

namespace Edge

def left : Edge → ℕ
  | .cross p _ | .exception p _ => p

def right : Edge → ℕ
  | .cross _ q => q
  | .exception p j => p+j+1

def payment : Edge → ℕ
  | .cross p q => p+q
  | .exception _ j => j

def correction : Edge → ℕ
  | .cross _ _ => 0
  | .exception p _ => 2*p+1

def indexSum (e : Edge) := e.left+e.right

theorem formal (e : Edge) : e.indexSum = e.payment + e.correction := by
  cases e <;> simp only [indexSum, left, right, payment, correction] <;> omega

theorem total (es : List Edge) :
    (es.map indexSum).sum = (es.map payment).sum + (es.map correction).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [map_cons, sum_cons, formal, ih]
    omega

end Edge

/-- The imbalance S is twice the vertex index sum less the endpoint
incidences and one copy of every marked index. -/
def weight (x y marks : List ℕ) (es : List Edge) : ℤ :=
  2*((x.sum : ℤ)+y.sum) - (es.map Edge.indexSum).sum - marks.sum

def excess (x y sums marks : List ℕ) : ℤ :=
  2*((x.sum : ℤ)+y.sum) - sums.sum - marks.sum

theorem excess_zero (x y sums marks : List ℕ) :
    excess x y sums marks = 0 ↔ Moment x y sums marks := by
  unfold excess Moment
  omega

private theorem range_total (n : ℕ) :
    2*((range n).sum : ℤ) = (n : ℤ)*(n-1 : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, sum_append, sum_singleton, Nat.cast_add, Nat.cast_succ]
    linarith

/-- Two copies of the X list minus the marks leave a complete list and
one shorter list. The imbalance Δ can be negative. -/
theorem whole_excess {U V p k : ℕ} {Δ : ℤ}
    (hk : 0 < k) (hp : p = 2*k-1) (hu : p ≤ U)
    (hd : (U : ℤ)-V = k-1+Δ) :
    2*excess (range U) (range V) (range (U+V-k)) (interval (U-p) p) =
      2*(k : ℤ)*(k-1 : ℤ) + Δ*(Δ-1) := by
  have he : range U = range (U-p) ++ interval (U-p) p := by
    rw [interval, ← range_add, Nat.sub_add_cancel hu]
  have hm := congrArg List.sum he
  rw [sum_append] at hm
  have hx := range_total U
  have hx' := range_total (U-p)
  have hy := range_total V
  have hz := range_total (U+V-k)
  have hU : (U : ℤ) = V+k-1+Δ := by omega
  have hU' : (↑(U-p : ℕ) : ℤ) = (U : ℤ)-2*k+1 := by omega
  have hn : (↑(U+V-k : ℕ) : ℤ) = (U : ℤ)+V-k := by omega
  have hb : ((range U).sum : ℤ) =
      (range (U-p)).sum + ((interval (U-p) p).sum : ℤ) := by omega
  rw [hU'] at hx'
  rw [hn] at hz
  rw [hU] at hx hx' hz
  unfold excess
  linarith only [hx,hx',hy,hz,hb]

/-- Joint partition of all ranks and all payments at the final boundary. -/
structure Partition (U V p k : ℕ) (x y sums marks px py pm : List ℕ) (es : List Edge) : Prop where
  xRanks : (x ++ px).Perm (range U)
  yRanks : (y ++ py).Perm (range V)
  paid : (sums ++ es.map Edge.payment).Perm (range (U+V-k))
  marked : (marks ++ pm).Perm (interval (U-p) p)

variable {U V p k : ℕ} {x y sums marks px py pm : List ℕ} {es : List Edge}

theorem Partition.split (h : Partition U V p k x y sums marks px py pm es) :
    excess (range U) (range V) (range (U+V-k)) (interval (U-p) p) =
      excess x y sums marks + weight px py pm es + (es.map Edge.correction).sum := by
  unfold excess weight
  rw [← h.xRanks.sum_eq, ← h.yRanks.sum_eq, ← h.paid.sum_eq, ← h.marked.sum_eq,
    sum_append, sum_append, sum_append, sum_append, Edge.total]
  omega

/-- The numerical target S + sum(2p+1) is equivalent to the exact moment
for the remaining positions, sums and ends. Both sides are doubled. -/
theorem final_moment {Δ : ℤ} (hk : 0 < k) (hp : p = 2*k-1) (hu : p ≤ U)
    (hd : (U : ℤ)-V = k-1+Δ)
    (h : Partition U V p k x y sums marks px py pm es) :
    Moment x y sums marks ↔
      2*(weight px py pm es + (es.map Edge.correction).sum) =
        2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) := by
  have he := whole_excess hk hp hu hd
  rw [h.split] at he
  rw [← excess_zero]
  omega

/-- Positive part of the distance below t, on a list of ranks. -/
def cap (t i : ℕ) : ℤ := ↑(t-i : ℕ)
def capped (t : ℕ) (xs : List ℕ) := (xs.map (cap t)).sum

def widthAt (t : ℕ) (xs ys zs : List ℕ) :=
  2*(capped t xs + capped t ys) - capped (2*t) zs

theorem capped_range (t n : ℕ) (ht : t ≤ n) :
    2*capped t (range n) = (t : ℤ)*(t+1 : ℤ) := by
  induction n, ht using Nat.le_induction with
  | base =>
    induction t with
    | zero => simp [capped]
    | succ t ih =>
      have e : cap (t+1) ∘ Nat.succ = cap t := by
        funext i
        simp [cap]
      unfold capped at ih ⊢
      rw [range_succ_eq_map, map_cons, map_map, e, sum_cons]
      have h : cap (t+1) 0 = (t : ℤ)+1 := by unfold cap; omega
      rw [h, Nat.cast_succ]
      linarith
  | succ n h ih =>
    unfold capped at ih ⊢
    rw [range_succ, map_append, sum_append, map_singleton, sum_singleton,
      show cap t n = 0 by unfold cap; omega, add_zero, ih]

theorem complete_width {t u v z : ℕ} (hu : t ≤ u) (hv : t ≤ v) (hz : 2*t ≤ z) :
    widthAt t (range u) (range v) (range z) = t := by
  unfold widthAt
  have he := capped_range (2*t) z hz
  push_cast at he
  linarith only [capped_range t u hu, capped_range t v hv, he]

namespace Edge

/-- An edge straddling t is charged the smaller distance to t. -/
def straddle (t : ℕ) (e : Edge) : ℤ :=
  ↑(min (t - min e.left e.right) (max e.left e.right - t) : ℕ)

def incidence (t : ℕ) (e : Edge) := cap t e.left + cap t e.right

def refund (t : ℕ) (e : Edge) := cap (2*t) e.payment - cap (2*t) e.indexSum

theorem crossing_refund (t p q : ℕ) : refund t (.cross p q) = 0 := by
  simp [refund, indexSum, left, right, payment]

theorem exception_refund (t p j : ℕ) :
    refund t (.exception p j) = cap (2*t) j - cap (2*t) (2*p+j+1) := by
  simp only [refund, payment, indexSum, left, right]
  rw [show p+(p+j+1) = 2*p+j+1 by omega]

theorem straddle_eq (t : ℕ) (e : Edge) :
    cap (2*t) e.payment = incidence t e - straddle t e + refund t e := by
  unfold incidence straddle refund indexSum cap
  omega

theorem straddle_sum (t : ℕ) (es : List Edge) :
    capped (2*t) (es.map payment) =
      (es.map (incidence t)).sum - (es.map (straddle t)).sum + (es.map (refund t)).sum := by
  induction es with
  | nil => simp [capped]
  | cons e es ih =>
    unfold capped at ih ⊢
    simp only [map_cons, sum_cons, straddle_eq, ih]
    omega

end Edge

/-- Each incidence and each prescribed mark subtracts one from the
coefficient two of its vertex in the positive-part sum. -/
def deficitAt (t : ℕ) (px py pm : List ℕ) (es : List Edge) :=
  2*(capped t px+capped t py) - (es.map (Edge.incidence t)).sum - capped t pm

theorem width_formula {t u v z : ℕ}
    (hu : t ≤ u) (hv : t ≤ v) (hz : 2*t ≤ z)
    (hx : (x ++ px).Perm (range u)) (hy : (y ++ py).Perm (range v))
    (hs : (sums ++ es.map Edge.payment).Perm (range z)) (pm : List ℕ) :
    widthAt t x y sums = t - deficitAt t px py pm es - capped t pm -
      (es.map (Edge.straddle t)).sum + (es.map (Edge.refund t)).sum := by
  have h := complete_width hu hv hz
  unfold widthAt capped at h
  rw [← (hx.map (cap t)).sum_eq, ← (hy.map (cap t)).sum_eq,
    ← (hs.map (cap (2*t))).sum_eq] at h
  simp only [map_append, sum_append] at h
  have k := Edge.straddle_sum t es
  unfold capped at k
  unfold widthAt deficitAt capped
  omega

private theorem pad {x px : List ℕ} {u : ℕ} (h : (x ++ px).Perm (range u)) (t : ℕ) :
    (x ++ interval u t ++ px).Perm (range (u+t)) := by
  rw [range_add]
  refine Perm.trans ?_ (h.append_right _)
  rw [append_assoc, append_assoc]
  exact perm_append_comm.append_left _

/-- Pad beyond the final prefixes, since near the last boundary some
terms of the infinite free lists can still contribute to the width. -/
theorem Partition.width (h : Partition U V p k x y sums marks px py pm es) (t : ℕ) :
    widthAt t (x ++ interval U t) (y ++ interval V t)
      (sums ++ interval (U+V-k) (2*t)) =
      t - deficitAt t px py pm es - capped t pm -
        (es.map (Edge.straddle t)).sum + (es.map (Edge.refund t)).sum :=
  width_formula (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    (pad h.xRanks t) (pad h.yRanks t) (pad h.paid (2*t)) pm

/-- The nonprincipal vertices on the extensions contribute two incidences
each, counting a mark as one incidence. Every principal vertex except the
root occurs once as a child. The root has one extra incidence. -/
structure Rooting (px py pm : List ℕ) (es : List Edge) (root : ℕ)
    (arcs : List (ℕ × ℕ)) (extra : List ℕ) : Prop where
  vertices : (px ++ py).Perm ((root :: arcs.map Prod.snd) ++ extra)
  incidences : (es.map Edge.left ++ es.map Edge.right ++ pm).Perm
    ((root :: (arcs.map Prod.fst ++ arcs.map Prod.snd)) ++ extra ++ extra)

def balance (f : ℕ → ℤ) (px py pm : List ℕ) (es : List Edge) :=
  2*((px.map f).sum+(py.map f).sum) - (es.map (fun e => f e.left+f e.right)).sum -
    (pm.map f).sum

private theorem sum_pair {α : Type*} (ls : List α) (f g : α → ℤ) :
    (ls.map (fun i => f i+g i)).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [map_cons, sum_cons, ih]
    omega

variable {root : ℕ} {arcs : List (ℕ × ℕ)} {extra : List ℕ}

theorem Rooting.balance (h : Rooting px py pm es root arcs extra) (f : ℕ → ℤ) :
    Opening.balance f px py pm es = f root +
      (arcs.map (fun a => f a.2-f a.1)).sum := by
  have he := (h.vertices.map f).sum_eq
  have hi := (h.incidences.map f).sum_eq
  simp only [map_append, map_cons, sum_append, sum_cons, map_map, Function.comp_def] at he hi
  have hs : (arcs.map (fun a => f a.2-f a.1)).sum =
      (arcs.map (fun a => f a.2)).sum - (arcs.map (fun a => f a.1)).sum := by
    clear h he hi
    induction arcs with
    | nil => simp
    | cons a arcs ih =>
      simp only [map_cons, sum_cons, ih]
      omega
  unfold Opening.balance
  rw [sum_pair es (fun e => f e.left) (fun e => f e.right), hs]
  omega

private theorem cast_total (xs : List ℕ) :
    (xs.map (fun i : ℕ => (i : ℤ))).sum = (xs.sum : ℤ) := by
  induction xs <;> simp [*]

theorem Rooting.weight (h : Rooting px py pm es root arcs extra) :
    Opening.weight px py pm es = root + (arcs.map (fun a => (a.2 : ℤ)-a.1)).sum := by
  have he := h.balance (fun i => (i : ℤ))
  have hs := cast_total (es.map Edge.indexSum)
  simp only [map_map, Function.comp_def, Edge.indexSum, Nat.cast_add] at hs
  unfold Opening.balance at he
  dsimp only at he
  rw [cast_total px, cast_total py, cast_total pm, hs] at he
  exact he

theorem Rooting.capped_weight (h : Rooting px py pm es root arcs extra) (t : ℕ) :
    (t : ℤ)-deficitAt t px py pm es = (min root t : ℕ) +
      (arcs.map (fun a => (min a.2 t : ℤ)-min a.1 t)).sum := by
  have he : deficitAt t px py pm es =
      cap t root + (arcs.map (fun a => cap t a.2-cap t a.1)).sum := h.balance (cap t)
  have hs : (arcs.map (fun a => cap t a.2-cap t a.1)).sum +
      (arcs.map (fun a => (min a.2 t : ℤ)-min a.1 t)).sum = 0 := by
    clear h he
    induction arcs with
    | nil => rfl
    | cons a arcs ih =>
      simp only [map_cons, sum_cons]
      unfold cap at ih ⊢
      omega
  unfold cap at he hs
  omega

def innerEdge (b : ℕ) (a : ℕ × ℕ) := Edge.exception (b+a.1) a.2

private theorem correction_total (b : ℕ) (tags : List (ℕ × ℕ)) :
    ((tags.map (innerEdge b)).map Edge.correction).sum =
      tags.length*(2*b+1)+2*(tags.map Prod.fst).sum := by
  induction tags with
  | nil => simp
  | cons a tags ih =>
    rw [map_cons, map_cons, sum_cons, ih, length_cons, Nat.succ_mul tags.length (2*b+1), map_cons, sum_cons]
    unfold innerEdge
    rw [Edge.correction]
    omega

/-- In the inner opening each tag is an offset with an exceptional
length minus one. The total condition depends only on the offsets. -/
theorem inner_target {Δ : ℤ} {b q r : ℕ} {tags : List (ℕ × ℕ)} {ordinary : List Edge}
    (hk : 0 < k) (hp : p = 2*k-1) (hu : p ≤ U) (hd : (U : ℤ)-V = k-1+Δ)
    (h : Partition U V p k x y sums marks px py pm es)
    (hr : Rooting px py pm es (b+q+r) arcs extra)
    (hord : ∀ e ∈ ordinary, e.correction = 0)
    (he : es.Perm (ordinary ++ tags.map (innerEdge b)))
    (hs : q*q = (2*tags.length+1)*b) :
    Moment x y sums marks ↔
      2*((↑(q*q+q+tags.length+r+2*(tags.map Prod.fst).sum : ℕ) : ℤ) +
        (arcs.map (fun a => (a.2 : ℤ)-a.1)).sum) =
        2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) := by
  have hz : (ordinary.map Edge.correction).sum = 0 := by
    clear he
    induction ordinary with
    | nil => rfl
    | cons h t ih =>
      rw [map_cons, sum_cons, hord _ (mem_cons_self ..), zero_add]
      exact ih (fun _ hx => hord _ (mem_cons_of_mem _ hx))
  have hs' : q*q = 2*(tags.length*b)+b := by
    rw [hs, Nat.add_mul, one_mul, Nat.mul_assoc]
  rw [final_moment hk hp hu hd h, hr.weight, (he.map Edge.correction).sum_eq,
    map_append, sum_append, hz, zero_add, correction_total, Nat.mul_add,
    Nat.mul_left_comm tags.length 2, Nat.mul_one, hs']
  omega

/-- Reinsert the prescribed part into the free path cover. This gives
the two vertex lists, both sets of marks and the payment inventory used
as the old forest input to the joining argument. -/
theorem Partition.complete {ps : List Path}
    (h : Partition U V p k x y sums marks px py pm es)
    (hc : Covers ps x y sums marks) :
    (ps.flatMap Path.xs ++ px).Perm (range U) ∧
    (ps.flatMap Path.ys ++ py).Perm (range V) ∧
    (ps.flatMap Path.sums ++ es.map Edge.payment).Perm (range (U+V-k)) ∧
    (ps.flatMap tips ++ pm).Perm (interval (U-p) p) ∧
    2*ps.length + pm.length = p := by
  refine ⟨(hc.x.append_right _).trans h.xRanks,(hc.y.append_right _).trans h.yRanks,
    (hc.pay.append_right _).trans h.paid,(hc.marked.append_right _).trans h.marked,?_⟩
  have he := h.marked.length_eq
  rw [length_append, hc.count, interval, length_map, length_range] at he
  exact he

/-- Combined width formula after the degree cancellation. -/
theorem Partition.width_spans (h : Partition U V p k x y sums marks px py pm es)
    (hr : Rooting px py pm es root arcs extra) (t : ℕ) :
    widthAt t (x ++ interval U t) (y ++ interval V t)
      (sums ++ interval (U+V-k) (2*t)) =
      (min root t : ℕ) + (arcs.map (fun a => (min a.2 t : ℤ)-min a.1 t)).sum -
        capped t pm - (es.map (Edge.straddle t)).sum + (es.map (Edge.refund t)).sum := by
  rw [h.width, hr.capped_weight]

#print axioms Partition.complete
#print axioms Partition.width_spans
#print axioms inner_target
#print axioms Rooting.weight
#print axioms Rooting.capped_weight
#print axioms Partition.width
#print axioms final_moment

end Cut.Opening
