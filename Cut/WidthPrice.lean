import Cut.WidthInventory

/-!
Symmetric prices may be evaluated before orienting the chains or
separating the two payment lists. In particular we may bound the
late part by grouping a chain with its two possible extensions.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q D t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    {d : I.Placement W Q} {f : Price}

def bill (s : Bool) (f : Price) (e : Step) :=
  if e.1.side = s then f e.1.rank e.2.rank else 0

def fee (s : Bool) (f : Price) (es : List Step) := (es.map (bill s f)).sum

theorem fee_add (s : Bool) (f : Price) (es fs : List Step) :
    fee s f (es ++ fs) = fee s f es + fee s f fs := by
  rw [fee,List.map_append,List.sum_append]
  rfl

theorem fee_one (s : Bool) (f : Price) (x y : Vertex) :
    fee s f [(x,y)] = if x.side = s then f x.rank y.rank else 0 := by
  rw [fee,List.map_singleton,List.sum_singleton]; rfl

theorem fee_reverse (s : Bool) {xs : List Step} (sym : ∀ a b, f a b = f b a)
    (same : ∀ x ∈ xs, x.1.side = x.2.side) :
    fee s f (reverseSteps xs) = fee s f xs := by
  rw [fee,fee,reverseSteps,List.map_map,List.map_reverse,List.sum_reverse]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  simp only [Function.comp_apply,bill,Prod.fst_swap,Prod.snd_swap,same x hx]
  rw [sym]

theorem fee_sequence (s b c : Bool) (f : Price) (r : ℕ → ℕ) (n : ℕ) :
    fee s f (sequence b c r n) = if b = s then run f r n else 0 := by
  rw [fee,sequence,List.map_map]
  have eq : (List.range n).toFinset = range n := by ext; simp
  rw [← List.sum_toFinset _ List.nodup_range,eq]
  by_cases h : b = s <;> simp [bill,pathVertex,h,run]

theorem paid_fee (s : Bool) (sym : ∀ a b, f a b = f b a)
    {xs : List Step} (legal : ∀ e ∈ xs, Legal I.u e) :
    (((xs.filter (fun e => e.1.side == s)).map paidEdge).map
      (fun e => f e.left e.right)).sum = fee s f xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have ok := legal e (List.mem_cons_self ..)
    have h := ih (fun i hi => legal i (List.mem_cons_of_mem _ hi))
    unfold fee at h ⊢
    rw [List.filter_cons,List.map_cons,List.sum_cons,bill]
    by_cases hs : e.1.side = s
    · rw [if_pos (beq_iff_eq.mpr hs),List.map_cons,List.map_cons,List.sum_cons,h,if_pos hs]
      rcases paid_ends ok with ⟨a,b⟩ | ⟨a,b⟩
      · rw [a,b]
      · rw [a,b,sym e.2.rank]
    · rw [if_neg (by simp [hs]),h,if_neg hs]; omega

structure Priced (d : I.Placement W Q) (s : Bool) (f : Price) (D : ℕ) : Prop where
  sym : ∀ a b, f a b = f b a
  band : ∀ y ∈ I.nextSet Q s,
    run f (d.runRanks s y) (length (I.nextPath W d.v s y)) ≤ 6*D
  mark : ∀ y ∈ I.targets Q s,
    f (I.lastPos W d.v s (d.r s) y) (d.endRank s y) ≤ 2*D
  inner : s = true → ∀ x y, max x y - min x y ≤ scale J h B m → f x y ≤ D

theorem priced_cuts (d : I.Placement W Q) (s : Bool) (t : ℕ) : Priced d s (cut t) 1 := by
  refine ⟨fun x y => by rw [cut,cut,min_comm x,max_comm x],?_,?_,?_⟩
  · intro y hy
    exact ((band_path d.parameters d.anchors (d.bands s) hy).count t).trans (by decide)
  · exact fun _ _ => (cut_le _ _ _).trans (by decide)
  · exact fun _ _ _ _ => cut_le _ _ _

theorem priced_loss (d : I.Placement W Q) (s : Bool) (t : ℕ) :
    Priced d s (charge t) (scale J h B m) := by
  refine ⟨fun x y => by rw [charge,charge,min_comm x,max_comm x],?_,?_,?_⟩
  · exact fun y hy => (band_path d.parameters d.anchors (d.bands s) hy).bound t
  · intro y hy
    have := mark_step d.parameters (d.bands s) hy
    unfold Initial.Placement.endRank charge
    omega
  · exact fun _ _ _ le => (charge_le _ _ _).trans le

#print axioms paid_fee
#print axioms priced_cuts
#print axioms priced_loss

theorem run_above {y : Task m} (hy : y ∈ I.nextSet Q false)
    (i : ℕ) (hi : i ≤ length (I.nextPath W d.v false y)) :
    I.top ≤ d.runRanks false y i := by
  let w := I.nextPath W d.v false y
  have b := d.bands false
  have h := d.anchors
  by_cases hz : i = 0
  · rw [hz,Initial.Placement.runRanks,b.placed.start y hy]
    rcases I.classify hy with ⟨j,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact (h.band _ (I.remainder_anchor hy false)).1
    · exact (h.band _ (I.long_anchor hy d.parameters.long)).1
    · have := (I.mem_extra.mp hy).1
      contradiction
  by_cases hn : i ≤ w.n
  · have mem : (y,i) ∈ Run.jobs (I.nextSet Q false) (I.nextPath W d.v false) :=
      Run.mem_jobs.mpr ⟨hy,show 1 ≤ i by omega,hn⟩
    exact (Nat.le_add_right _ _).trans (b.band _ mem).1
  change i ≤ w.n+w.joined.toNat at hi
  have hj : w.joined = true := by
    cases he : w.joined
    · simp [he] at hi; omega
    · rfl
  rw [hj,Bool.toNat_true] at hi
  rw [show i = w.n+1 by omega,Initial.Placement.runRanks,b.placed.finish _ hy hj]
  rcases I.classify hy with ⟨j,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact (h.band _ (I.remainder_anchor hy true)).1
  · contradiction
  · contradiction

theorem priced_zero (d : I.Placement W Q) (ht : t ≤ I.top) : Priced d false (charge t) 0 := by
  refine ⟨fun x y => by rw [charge,charge,min_comm x,max_comm x],?_,?_,by simp⟩
  · intro y hy
    refine le_of_eq (Finset.sum_eq_zero ?_)
    intro i hi
    have := run_above (d := d) hy i (mem_range.mp hi).le
    have := run_above (d := d) hy (i+1) (mem_range.mp hi)
    unfold charge
    omega
  · intro y hy
    have hl := ((d.bands false).span d.parameters hy).1
    have low : I.top ≤ I.lastPos W d.v false (d.r false) y := (Nat.le_add_right _ _).trans hl
    have := (mark_step d.parameters (d.bands false) hy).1
    unfold charge Initial.Placement.endRank
    omega

#print axioms priced_zero

end Cut.Join.Grid.Width
