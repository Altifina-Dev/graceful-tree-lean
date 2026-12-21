import Cut.Prepare

/-!
Derive the sorted free ranks and final geometry directly from the
positions and edges of the prescribed part.
-/

namespace Cut.Opening.Prepare
open List Exchange

def unused (xs used : List ℕ) := xs.filter (· ∉ used)

private theorem unused_partition {xs used : List ℕ} (h : xs.Nodup) (hd : used.Nodup)
    (hs : used ⊆ xs) : (unused xs used ++ used).Perm xs := by
  have hn : (unused xs used ++ used).Nodup := by
    refine nodup_append.mpr ⟨h.filter _,hd,?_⟩
    intro i hi j hj eq
    exact of_decide_eq_true (mem_filter.mp hi).2 (eq.symm ▸ hj)
  apply (perm_ext_iff_of_nodup hn h).mpr
  intro i
  simp only [unused,mem_append,mem_filter,decide_eq_true_eq]
  exact ⟨fun hit => hit.elim And.left (fun h => hs h),fun hi => by
    by_cases hm : i ∈ used
    · exact .inr hm
    · exact .inl ⟨hi,hm⟩⟩

/-- All four prescribed lists must be simple and in their respective
target intervals. -/
structure Placed (U V p k : ℕ) (px py pm : List ℕ) (es : List Edge) : Prop where
  x : px.Nodup
  y : py.Nodup
  marks : pm.Nodup
  sums : (es.map Edge.payment).Nodup
  inX : px ⊆ range U
  inY : py ⊆ range V
  inMarks : pm ⊆ interval (U-p) p
  inSums : es.map Edge.payment ⊆ range (U+V-k)

def free (U V p k : ℕ) (px py pm : List ℕ) (es : List Edge) : Goal :=
  ⟨unused (range U) px,unused (range V) py,unused (range (U+V-k)) (es.map Edge.payment),
    unused (interval (U-p) p) pm⟩

variable {U V p k B D N d l s : ℕ} {Δ : ℤ} {px py pm : List ℕ}
    {es : List Edge} {last : Cutoff} {js : List Cutoff}

theorem free_sorted : Sorted (free U V p k px py pm es) :=
  ⟨pairwise_lt_range.filter _,pairwise_lt_range.filter _,pairwise_lt_range.filter _⟩

theorem Placed.partition (h : Placed U V p k px py pm es) :
    let G := free U V p k px py pm es
    Partition U V p k G.x G.y G.sums G.marks px py pm es :=
  ⟨unused_partition nodup_range h.x h.inX,unused_partition nodup_range h.y h.inY,
    unused_partition nodup_range h.sums h.inSums,
    unused_partition (interval_nodup _ _) h.marks h.inMarks⟩

theorem Placed.geometry (h : Placed U V p k px py pm es)
    (hl : 2 ≤ l) (top : Top U V p k Δ last s px py pm es) (low : Bottom U V k d l px py es)
    (checks : Checks B D N U V k px py es last js (first d l)) :
    Geometry B D N (free U V p k px py pm es) true (js.map (fun _ => true)) (squareStart d l) :=
  checks.geometry h.partition free_sorted top low hl

/-- A direct opening only needs prescribed lists and tests on the
integer parameters. The positions of all free vertices are outputs. -/
theorem placed_cover (oracle : IntervalPrinciple) :
    ∃ D N : ℕ, 4 ≤ D ∧ ∀ {U V p k B d l s : ℕ} {Δ : ℤ} {px py pm : List ℕ}
      {es : List Edge} {last : Cutoff} {js : List Cutoff},
      2 ≤ l → 4*l-2 ≤ B → Placed U V p k px py pm es →
      Top U V p k Δ last s px py pm es → Bottom U V k d l px py es →
      2*(weight px py pm es + (es.map Edge.correction).sum) =
        2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) →
      Checks B D N U V k px py es last js (first d l) →
      ∃ ps : List Path, (ps.flatMap Path.xs ++ px).Perm (range U) ∧
        (ps.flatMap Path.ys ++ py).Perm (range V) ∧
        (ps.flatMap Path.sums ++ es.map Edge.payment).Perm (range (U+V-k)) ∧
        (ps.flatMap tips ++ pm).Perm (interval (U-p) p) ∧
        ps.length+s = k ∧
        ∀ q ∈ ps, 0 < q.edges.length ∧ q.edges.length ≤ 2*B+14+8*(js.length+1) := by
  obtain ⟨D,N,hD,run⟩ := direct_cover oracle
  refine ⟨D,N,hD,?_⟩
  intro U V p k B d l s Δ px py pm es last js hl hb placed top low eq checks
  exact run hl hb free_sorted placed.partition top low eq checks

#print axioms Placed.geometry
#print axioms placed_cover

end Cut.Opening.Prepare
