import Cut.PrepareStart

/-!
Derive the start and end inventories from the prescribed opening.
At the top the only prescribed X positions in the final interval
are the prescribed marks. At the bottom the first d sums are paid,
and the next two square lengths are untouched.
-/

namespace Cut.Opening.Prepare
open List Exchange

variable {U V p k d l : ℕ} {G : Goal} {px py pm : List ℕ} {es : List Edge}

structure Bottom (U V k d l : ℕ) (px py : List ℕ) (es : List Edge) : Prop where
  xRoom : (first d l).b+(first d l).l ≤ U
  yRoom : (first d l).b ≤ V
  zRoom : d+2*(first d l).b ≤ U+V-k
  x : ∀ i ∈ px, (first d l).b+(first d l).l ≤ i
  y : ∀ i ∈ py, (first d l).b ≤ i
  missing : range d ⊆ es.map Edge.payment
  gap : ∀ i ∈ es.map Edge.payment, i < d ∨ d+2*(first d l).b ≤ i

theorem simple (h : Partition U V p k G.x G.y G.sums G.marks px py pm es) : G.simple :=
  ⟨(h.xRanks.symm.nodup nodup_range).of_append_left,
   (h.yRanks.symm.nodup nodup_range).of_append_left,
   (h.paid.symm.nodup nodup_range).of_append_left,
   (h.marked.symm.nodup (interval_nodup _ _)).of_append_left⟩

theorem Bottom.start (b : Bottom U V k d l px py es)
    (h : Partition U V p k G.x G.y G.sums G.marks px py pm es) : Start G d l := by
  constructor
  · intro i hi
    have := mem_range.mp hi
    have hi' := h.xRanks.symm.subset (mem_range.mpr (lt_of_lt_of_le this b.xRoom))
    exact (mem_append.mp hi').resolve_right (fun k => Nat.not_lt.mpr (b.x _ k) this)
  · intro i hi
    have := mem_range.mp hi
    have hi' := h.yRanks.symm.subset (mem_range.mpr (lt_of_lt_of_le this b.yRoom))
    exact (mem_append.mp hi').resolve_right (fun k => Nat.not_lt.mpr (b.y _ k) this)
  · intro i hi
    have he := mem_interval_iff.mp hi
    have hi' := h.paid.symm.subset (mem_range.mpr (lt_of_lt_of_le he.2 b.zRoom))
    exact (mem_append.mp hi').resolve_right (fun k => by have := b.gap _ k; omega)
  · intro i hi
    have hd := (nodup_append.mp (h.paid.symm.nodup nodup_range)).2.2
    exact le_of_not_gt (fun hl => hd i hi i (b.missing (mem_range.mpr hl)) rfl)

/-- The s prescribed components have one fewer than twice s marks.
Ordinary crossings and an equal number of exceptions on each side
give the signed vertex imbalance. -/
structure Top (U V p k : ℕ) (Δ : ℤ) (j : Cutoff) (s : ℕ)
    (px py pm : List ℕ) (es : List Edge) : Prop where
  pos : 0 < k
  count : p = 2*k-1
  room : p ≤ U
  width : j.l+s = k
  sizes : U = j.t+j.l
  total : (U : ℤ)-V = k-1+Δ
  balance : (px.length : ℤ)-py.length = Δ+s-1
  components : es.length+s = px.length+py.length
  marks : pm.length+1 = 2*s
  marked : ∀ i ∈ px, U-p ≤ i → i ∈ pm
  used : pm ⊆ px
  lower : ∀ i ∈ px, i < j.t

namespace Top
variable {Δ : ℤ} {j : Cutoff} {s : ℕ} (a : Top U V p k Δ j s px py pm es)
    (h : Partition U V p k G.x G.y G.sums G.marks px py pm es)

include a h

theorem sizes_free :
    G.x.length = G.y.length+j.l ∧ G.sums.length = 2*G.y.length ∧ G.marks.length = 2*j.l := by
  have hx := h.xRanks.length_eq
  have hy := h.yRanks.length_eq
  have hz := h.paid.length_eq
  have hm := h.marked.length_eq
  rw [length_append,length_range] at hx hy
  rw [length_append,length_map,length_range] at hz
  rw [length_append,interval,length_map,length_range] at hm
  have := a.total
  have := a.balance
  have := a.pos
  have := a.count
  have := a.room
  have := a.width
  have := a.components
  have := a.marks
  omega

theorem rank : before j.t G.x = G.y.length := by
  have eq := (h.xRanks.filter (· < j.t)).length_eq
  rw [filter_append,length_append] at eq
  have hp : px.filter (· < j.t) = px :=
    filter_eq_self.mpr (fun _ hi => decide_eq_true (a.lower _ hi))
  rw [hp] at eq
  have hc : before j.t (range U) = j.t := by
    have ht := (initial_interval (xs := range U) (u := 0) (n := j.t) pairwise_lt_range
      (fun _ _ => Nat.zero_le _) (fun _ hi => mem_range.mpr (by
        have := mem_interval_iff.mp hi; have := a.sizes; omega))).1
    rwa [zero_add] at ht
  change before j.t G.x + px.length = before j.t (range U) at eq
  have hx := h.xRanks.length_eq
  rw [length_append,length_range] at hx
  have := a.sizes
  have := (a.sizes_free h).1
  omega

theorem suffix (sorted : Sorted G) :
    (G.x.drop (G.y.length-j.l)).Perm G.marks := by
  have eq : ∀ i, i ∈ G.marks ↔ i ∈ G.x ∧ U-p ≤ i := by
    intro i
    have disX := (nodup_append.mp (h.xRanks.symm.nodup nodup_range)).2.2
    have disM := (nodup_append.mp (h.marked.symm.nodup (interval_nodup _ _))).2.2
    constructor
    · intro hi
      have he := mem_interval_iff.mp (h.marked.subset (mem_append_left _ hi))
      have ht := a.room
      have hx := h.xRanks.symm.subset (mem_range.mpr (show i < U by omega))
      exact ⟨(mem_append.mp hx).resolve_right (fun hp => disM i hi i (a.marked _ hp he.1) rfl),he.1⟩
    · rintro ⟨hx,hl⟩
      have he := mem_range.mp (h.xRanks.subset (mem_append_left _ hx))
      have ht := a.room
      have hm := h.marked.symm.subset (mem_interval_iff.mpr ⟨hl,by omega⟩)
      exact (mem_append.mp hm).resolve_right (fun hp => disX i hx i (a.used hp) rfl)
  let n := before (U-p) G.x
  have he : (G.x.drop n).Perm G.marks := by
    apply (perm_ext_iff_of_nodup (simple h).1.drop (simple h).2.2.2).mpr
    intro i
    rw [eq]
    constructor
    · intro hi
      exact ⟨mem_of_mem_drop hi,before_drop sorted.x le_rfl _ hi⟩
    · rintro ⟨hi,hl⟩
      rw [← take_append_drop n G.x] at hi
      exact (mem_append.mp hi).resolve_left (fun k =>
        Nat.not_lt.mpr hl (before_take sorted.x le_rfl _ k))
  have len := he.length_eq
  rw [length_drop] at len
  have hs := a.sizes_free h
  have hn : n ≤ G.x.length := length_filter_le _ _
  rw [show G.y.length-j.l = n by omega]
  exact he

theorem finish (sorted : Sorted G) (loc : j.Local G) : j.Finish G := by
  have hl := a.sizes_free h
  have hb : j.b = G.y.length := loc.rank.symm.trans (a.rank h)
  exact ⟨loc,by omega,hb.symm,by omega,by rw [hb]; exact a.suffix h sorted⟩

#print axioms finish

end Top
end Cut.Opening.Prepare
