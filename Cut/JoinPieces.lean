import Cut.Scale

/-!
Select a leaf piece for the inner opening. Components are represented by
the first long chain encountered towards the root, with one additional
representative for the piece containing the root. Count both incidences
of each long chain to find two end pieces.
-/

namespace Cut.Join

open G57 Finset

abbrev Principal (m : ℕ) := Option (Fin m)

variable {m : ℕ} {p : SkeletonShape m} {L : ChainLengths m}

/-- Variables can be defined at every principal vertex by a recurrence
from its parent. After enough simultaneous rounds all values stabilize. -/
theorem rooted_values {α : Type} (hr : p.Rooted) (root : α) (f : Fin m → α → α) :
    ∃ a : Principal m → α, a none = root ∧ ∀ i, a (some i) = f i (a (p i)) := by
  obtain ⟨d,h⟩ := hr
  let step : (Principal m → α) → Principal m → α :=
    fun a x => x.elim root (fun i => f i (a (p i)))
  let v : ℕ → Principal m → α := fun n => step^[n] (fun _ => root)
  have he (n) : v (n+1) = step (v n) := Function.iterate_succ_apply' ..
  have hn (n) : v n none = root := by
    cases n
    · rfl
    · rw [he]; rfl
  have stable (n : ℕ) (i : Fin m) (hi : d i ≤ n) : v (n+2) (some i) = v (n+1) (some i) := by
    induction n generalizing i with
    | zero =>
      rw [he 1,he 0]
      change f i (step (v 0) (p i)) = f i (v 0 (p i))
      cases hp : p i with
      | none => rfl
      | some j => have := h i j hp; omega
    | succ n ih =>
      rw [he (n+2)]
      conv_rhs => rw [he (n+1)]
      change f i (v (n+2) (p i)) = f i (v (n+1) (p i))
      cases hp : p i with
      | none => rw [hn,hn]
      | some j => rw [ih j (by have := h i j hp; omega)]
  let n := univ.sup d
  refine ⟨v (n+1),hn _,?_⟩
  intro i
  rw [← stable n i (le_sup (mem_univ i))]
  rw [he (n+1)]
  rfl

theorem attachment_colors (L : ChainLengths m) (hr : p.Rooted) :
    ∃ color : Principal m → Bool, color none = false ∧ ∀ i, L.len i % 2 =
      ((color (some i)).toNat + (color (p i)).toNat) % 2 := by
  obtain ⟨color,hc,h⟩ := rooted_values hr false (fun i c =>
    if L.len i % 2 = 0 then c else !c)
  refine ⟨color,hc,?_⟩
  intro i
  rw [h]
  cases color (p i) <;> split <;> simp <;> omega

variable {long : Finset (Fin m)} {rep : Principal m → Principal m}

def pieces (long : Finset (Fin m)) : Finset (Principal m) := insert none (long.image some)

def part (rep : Principal m → Principal m) (x : Principal m) :=
  univ.filter (fun y => rep y = x)

structure CutAt (p : SkeletonShape m) (long : Finset (Fin m))
    (rep : Principal m → Principal m) : Prop where
  root : rep none = none
  rule : ∀ i, rep (some i) = if i ∈ long then some i else rep (p i)

theorem pieces_card (long : Finset (Fin m)) : (pieces long).card = long.card + 1 := by
  rw [pieces,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _)]

theorem cut_at (hr : p.Rooted) (long : Finset (Fin m)) : ∃ rep, CutAt p long rep := by
  obtain ⟨rep,hn,h⟩ := rooted_values hr (none : Principal m)
    (fun i x => if i ∈ long then some i else x)
  exact ⟨rep,hn,h⟩

namespace CutAt

variable (h : CutAt p long rep)
include h

theorem rank (hr : p.Rooted) :
    ∃ d : Principal m → ℕ, (∀ i, d (p i) < d (some i)) ∧
      ∀ x, rep x ∈ pieces long ∧ d (rep x) ≤ d x := by
  obtain ⟨d,hd⟩ := hr
  let e := fun x : Principal m => x.elim 0 (fun i => d i + 1)
  have he (i) : e (p i) < e (some i) := by
    cases hp : p i with
    | none => exact Nat.succ_pos _
    | some j => exact Nat.succ_lt_succ (hd i j hp)
  refine ⟨e,he,?_⟩
  intro x
  induction x using WellFounded.induction (measure e).wf with
  | h x ih =>
    cases x with
    | none => rw [h.root]; exact ⟨mem_insert_self ..,le_rfl⟩
    | some i =>
      rw [h.rule]
      split
      · rename_i hi
        exact ⟨mem_insert_of_mem (mem_image_of_mem some hi),le_rfl⟩
      · obtain ⟨hm,hb⟩ := ih (p i) (he i)
        exact ⟨hm,hb.trans (he i).le⟩

end CutAt

#print axioms rooted_values
#print axioms attachment_colors
#print axioms CutAt.rank

def incidences (p : SkeletonShape m) (long : Finset (Fin m))
    (rep : Principal m → Principal m) (x : Principal m) :=
  long.filter (fun i => some i = x ∨ rep (p i) = x)

namespace CutAt

variable (h : CutAt p long rep)
include h

theorem distinct (hr : p.Rooted) (i : Fin m) : rep (p i) ≠ some i := by
  obtain ⟨d,lt,le⟩ := h.rank hr
  intro he
  have ha := (le (p i)).2
  rw [he] at ha
  exact (lt i).not_ge ha

theorem positive (hr : p.Rooted) (hl : long.Nonempty) (x : Principal m) (hx : x ∈ pieces long) :
    0 < (incidences p long rep x).card := by
  apply card_pos.mpr
  rcases mem_insert.mp hx with rfl | hx
  · obtain ⟨d,lt,le⟩ := h.rank hr
    obtain ⟨i,hi,least⟩ := exists_min_image long (fun i => d (some i)) hl
    have e : rep (p i) = none := by
      rcases mem_insert.mp (le (p i)).1 with h | h
      · exact h
      obtain ⟨j,hj,hj'⟩ := mem_image.mp h
      have ha := least j hj
      have hb := (le (p i)).2
      rw [hj'] at ha
      exact ((lt i).not_ge (ha.trans hb)).elim
    exact ⟨i,mem_filter.mpr ⟨hi,Or.inr e⟩⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨i,mem_filter.mpr ⟨hi,Or.inl rfl⟩⟩

theorem degree_sum (hr : p.Rooted) :
    ∑ x ∈ pieces long, (incidences p long rep x).card = 2 * long.card := by
  obtain ⟨_,_,le⟩ := h.rank hr
  have pair (x : Principal m) : (incidences p long rep x).card =
      (long.filter (fun i => some i = x)).card + (long.filter (fun i => rep (p i) = x)).card := by
    have he : incidences p long rep x = (long.filter (fun i => some i = x)) ∪
        (long.filter (fun i => rep (p i) = x)) := by
      ext i
      simp only [incidences,mem_filter,mem_union]
      tauto
    rw [he,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro i hi hj
    exact h.distinct hr i ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
  simp only [pair,sum_add_distrib]
  rw [sum_card_fiberwise_eq_card_filter long (pieces long) some,
    sum_card_fiberwise_eq_card_filter long (pieces long) (fun i => rep (p i)),
    filter_eq_self.mpr (show ∀ i ∈ long, some i ∈ pieces long from
      fun _ hi => mem_insert_of_mem (mem_image_of_mem some hi)),
    filter_eq_self.mpr (fun i _ => (le (p i)).1),two_mul]

theorem leaf_pieces (hr : p.Rooted) (hl : long.Nonempty) :
    ∃ x ∈ pieces long, ∃ y ∈ pieces long, x ≠ y ∧
      (incidences p long rep x).card = 1 ∧ (incidences p long rep y).card = 1 := by
  let deg := fun x => (incidences p long rep x).card
  have le : ∑ _ ∈ pieces long, (2:ℕ) ≤ ∑ x ∈ pieces long,
      (deg x + if deg x = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x hx
    have : 0 < deg x := h.positive hr hl x hx
    split <;> omega
  rw [sum_add_distrib,sum_boole,sum_const,smul_eq_mul,Nat.cast_id,pieces_card,
    show ∑ x ∈ pieces long, deg x = 2*long.card from h.degree_sum hr] at le
  have ht : 1 < ((pieces long).filter (fun x => deg x = 1)).card := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ht
  exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,ne,
    (mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

theorem small_leaf (hr : p.Rooted) (hl : long.Nonempty) :
    ∃ x ∈ pieces long, (incidences p long rep x).card = 1 ∧
      2 * (part rep x).card ≤ m+1 := by
  obtain ⟨x,hx,y,hy,ne,dx,dy⟩ := h.leaf_pieces hr hl
  have hd : Disjoint (part rep x) (part rep y) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hc := card_le_univ (part rep x ∪ part rep y)
  rw [card_union_of_disjoint hd,Fintype.card_option,Fintype.card_fin] at hc
  by_cases e : 2 * (part rep x).card ≤ m+1
  · exact ⟨x,hx,dx,e⟩
  · exact ⟨y,hy,dy,by omega⟩

end CutAt

#print axioms CutAt.small_leaf

def selected (L : ChainLengths m) (q : ℕ) :=
  Finset.univ.filter (fun i => q ≤ L.len i)

/-- A single long chain is cut between the two openings. The Bool
value true denotes the smaller, inner side. -/
structure Division (L : ChainLengths m) (p : SkeletonShape m) (q : ℕ)
    (side color : Principal m → Bool) (cut : Fin m) : Prop where
  connection : q ≤ L.len cut
  separated : side (some cut) ≠ side (p cut)
  others : ∀ i, i ≠ cut → q ≤ L.len i → side (some i) = false ∧ side (p i) = false
  short : ∀ i, L.len i < q → side (some i) = side (p i)
  small : 2 * (univ.filter (fun v => side v = true)).card ≤ m+1
  parity : ∀ i, L.len i % 2 = ((color (some i)).toNat + (color (p i)).toNat) % 2

theorem divide {q : ℕ} (hr : p.Rooted) (hl : (selected L q).Nonempty) :
    ∃ side color cut, Division L p q side color cut := by
  obtain ⟨rep,h⟩ := cut_at hr (selected L q)
  obtain ⟨x,_,leaf,small⟩ := h.small_leaf hr hl
  obtain ⟨cut,he⟩ := card_eq_one.mp leaf
  have hc : cut ∈ incidences p (selected L q) rep x := by rw [he]; simp
  obtain ⟨hc,ends⟩ := mem_filter.mp hc
  obtain ⟨color,_,parity⟩ := attachment_colors L hr
  let side := fun v => decide (rep v = x)
  refine ⟨side,color,cut,(mem_filter.mp hc).2,?_,?_,?_,?_,parity⟩
  · have ne := h.distinct hr cut
    simp only [side,h.rule,if_pos hc]
    rcases ends with rfl | rfl <;> simp [ne,Ne.symm ne]
  · intro i hn hi
    have hm : i ∈ selected L q := mem_filter.mpr ⟨mem_univ _,hi⟩
    have not_in : i ∉ incidences p (selected L q) rep x := by rw [he]; simpa
    have hl : some i ≠ x := fun e => not_in (mem_filter.mpr ⟨hm,Or.inl e⟩)
    have hr : rep (p i) ≠ x := fun e => not_in (mem_filter.mpr ⟨hm,Or.inr e⟩)
    simp [side,h.rule,hm,hl,hr]
  · intro i hi
    have hn : i ∉ selected L q := fun hm => hi.not_ge (mem_filter.mp hm).2
    simp [side,h.rule,hn]
  · simpa only [side,decide_eq_true_eq] using small

theorem divide_at_scale {G B N K h : ℕ} (hr : p.Rooted) (order : L.order = N+1)
    (fit : Scale.Fits G B m N h) (hm : 0 < m) (hK : K ≤ G*B) :
    ∃ side color cut, Division L p (K*h) side color cut := by
  have hs : ∑ i, L.len i = N := Nat.add_right_cancel order
  obtain ⟨i,hi⟩ := Scale.has_long_chain fit hK L.len hs hm
  exact divide hr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem enumerate_chains {q : ℕ} {side color : Principal m → Bool} {cut : Fin m}
    (d : Division L p q side color cut) :
    ∃ (short : List (Fin m)) (s : ℕ) (name : ℕ → Fin m),
      (short ++ (List.range s).map name).Perm (List.finRange m) ∧
      (∀ i ∈ short, L.len i < q) ∧ (∀ j < s, q ≤ L.len (name j)) ∧ ∃ j < s, name j = cut := by
  let test := fun i => decide (L.len i < q)
  let short := (List.finRange m).filter test
  let ls := (List.finRange m).filter (fun i => !test i)
  let name := fun j : ℕ => ls[j]?.getD cut
  have he : (List.range ls.length).map name = ls := by
    refine List.ext_getElem (by simp) ?_
    intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    simp only [name,List.getElem?_eq_getElem hi,Option.getD_some]
  refine ⟨short,ls.length,name,?_,?_,?_,?_⟩
  · rw [he]
    exact List.filter_append_perm test _
  · intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro j hj
    have hm : name j ∈ ls := he ▸ List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
    simpa [ls,test] using hm
  · have hm : cut ∈ ls := by simp [ls,test,d.connection]
    rw [← he,List.mem_map] at hm
    simpa only [List.mem_range] using hm

#print axioms divide_at_scale
#print axioms enumerate_chains

end Cut.Join
