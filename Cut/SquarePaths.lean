import Cut.Square
import Mathlib.Data.List.ProdSigma
import Cut.LayerMatch

/-!
Convert the explicit integer ranks of the squares into lists of paths
accepted by the layer extension theorem. A row is indexed by (copy,t).
Within a row the X slots run through a consecutive range of z. There is
one fewer Y slot, and each Y slot supplies two consecutive edges.
-/

namespace Cut.Opening
namespace Initial

open List Exchange


private structure Enumerates {α : Type*} (ls : List α) (s : Set α) : Prop where
  unique : ls.Nodup
  mem : ∀ i, i ∈ ls ↔ i ∈ s

private theorem enumerate_rows {α β : Type*} {ls : List α} {s : Set α}
    (h : Enumerates ls s) (read : α → List β) (key : β → α) (t : Set β)
    (distinct : ∀ i ∈ s, (read i).Nodup)
    (mem : ∀ i ∈ s, ∀ b, b ∈ read i ↔ b ∈ t ∧ key b = i)
    (total : Set.MapsTo key t s) : Enumerates (ls.flatMap read) t := by
  constructor
  · apply nodup_flatMap.mpr
    refine ⟨fun i hi => distinct i ((h.mem _).mp hi), ?_⟩
    exact h.unique.imp_of_mem fun {i j} hi hj hij b hbi hbj =>
      hij (((mem i ((h.mem _).mp hi) b).mp hbi).2.symm.trans
        ((mem j ((h.mem _).mp hj) b).mp hbj).2)
  · intro b
    rw [mem_flatMap]
    constructor
    · rintro ⟨i,hi,hb⟩
      exact ((mem i ((h.mem _).mp hi) b).mp hb).1
    · intro hb
      exact ⟨key b, (h.mem _).mpr (total hb), (mem _ (total hb) _).mpr ⟨hb,rfl⟩⟩

private theorem rank_perm {α : Type*} {ls : List α} {s : Set α} (h : Enumerates ls s)
    {f : α → ℤ} {u v : ℤ} (hf : Set.BijOn f s (Cyclic.interval u v))
    (b n : ℕ) (hu : u = b) (hv : v = (b : ℤ)+n) (g : α → ℕ)
    (hg : ∀ i ∈ s, (g i : ℤ) = f i) : (ls.map g).Perm (interval b n) := by
  have hd : (ls.map g).Nodup := by
    refine h.unique.map_on ?_
    intro i hi j hj eq
    have hi' := (h.mem i).mp hi
    have hj' := (h.mem j).mp hj
    apply hf.injOn hi' hj'
    rw [← hg i hi', ← hg j hj', eq]
  have hr : (interval b n).Nodup := nodup_range.map (fun _ _ he => Nat.add_left_cancel he)
  rw [perm_ext_iff_of_nodup hd hr]
  intro y
  rw [mem_map, mem_interval_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hi' := (h.mem i).mp hi
    obtain ⟨a,c⟩ := hf.mapsTo hi'
    have := hg i hi'
    omega
  · intro hy
    obtain ⟨i,hi,he⟩ := hf.surjOn (show (y : ℤ) ∈ Cyclic.interval u v from ⟨by omega,by omega⟩)
    have := hg i hi
    exact ⟨i, (h.mem _).mpr hi, by omega⟩

abbrev ID := ℤ × ℤ
abbrev Key := ℤ × Cyclic.Slot
abbrev Link := ℤ × Cyclic.EdgeSlot

def ids (a l : ℕ) : List ID :=
  ((range a).map Nat.cast) ×ˢ ((range l).map Nat.cast)

private theorem id_list (a l : ℕ) :
    Enumerates (ids a l) (Cyclic.first a ×ˢ Cyclic.first l) := by
  have cast (n : ℕ) (z : ℤ) : z ∈ (range n).map Nat.cast ↔ z ∈ Cyclic.first n := by
    rw [mem_map]
    simp only [mem_range, Cyclic.first, Cyclic.mem_interval]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro hz; exact ⟨z.toNat,by omega,by omega⟩
  have inj : Function.Injective (Nat.cast : ℕ → ℤ) := by intro i j h; omega
  constructor
  · exact (nodup_range.map inj).product (nodup_range.map inj)
  · rintro ⟨x,t⟩
    rw [ids, mem_product, cast, cast]
    rfl

def slots (x t z : ℤ) : ℕ → List Key
  | 0 => []
  | n+1 => (x,t,z) :: slots x t (z+1) n

theorem mem_slots (x t z : ℤ) (n : ℕ) (p : Key) :
    p ∈ slots x t z n ↔ p.1 = x ∧ p.2.1 = t ∧ z ≤ p.2.2 ∧ p.2.2 < z+n := by
  rcases p with ⟨y,u,w⟩
  induction n generalizing z with
  | zero => simp [slots]
  | succ n ih =>
    rw [slots, mem_cons, ih]
    simp only [Prod.mk.injEq]
    omega

theorem unique_slots (x t z : ℤ) (n : ℕ) : (slots x t z n).Nodup := by
  induction n generalizing z with
  | zero => simp [slots]
  | succ n ih =>
    rw [slots, nodup_cons, mem_slots]
    exact ⟨by simp, ih _⟩

def rowSize (l t : ℤ) := (2*(l-t)-1).toNat

def xSlots (l : ℤ) (i : ID) := slots i.1 i.2 (i.2+1-l) (rowSize l i.2 + 1)
def ySlots (l : ℤ) (i : ID) := slots i.1 i.2 (i.2+1-l) (rowSize l i.2)
def endSlots (l : ℤ) (i : ID) : List Key := [(i.1,i.2,i.2+1-l), (i.1,i.2,l-i.2)]

def rowKey (p : Key) : ID := (p.1,p.2.1)

private theorem all_x (a l : ℕ) :
    Enumerates ((ids a l).flatMap (xSlots l)) (Cyclic.first a ×ˢ Cyclic.xs l) := by
  refine enumerate_rows (id_list a l) _ rowKey _ (fun _ _ => unique_slots ..) ?_ ?_
  · rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,u,z⟩
    simp only [xSlots, mem_slots, Set.mem_prod, Cyclic.xs, Set.mem_setOf_eq, rowKey,
      Prod.mk.injEq, Cyclic.first, Cyclic.mem_interval, rowSize] at *
    omega
  · exact fun _ hp => ⟨hp.1,hp.2.1⟩

private theorem all_y (a l : ℕ) :
    Enumerates ((ids a l).flatMap (ySlots l)) (Cyclic.first a ×ˢ Cyclic.ys l) := by
  refine enumerate_rows (id_list a l) _ rowKey _ (fun _ _ => unique_slots ..) ?_ ?_
  · rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,u,z⟩
    simp only [ySlots, mem_slots, Set.mem_prod, Cyclic.ys, Set.mem_setOf_eq, rowKey,
      Prod.mk.injEq, Cyclic.first, Cyclic.mem_interval, rowSize] at *
    omega
  · exact fun _ hp => ⟨hp.1,hp.2.1⟩

private theorem all_ends (a l : ℕ) :
    Enumerates ((ids a l).flatMap (endSlots l)) (Cyclic.first a ×ˢ Cyclic.ends l) := by
  refine enumerate_rows (id_list a l) _ rowKey _ ?_ ?_ ?_
  · rintro ⟨x,t⟩ ⟨_,ht⟩
    simp only [Cyclic.first, Cyclic.mem_interval] at ht
    simp [endSlots]
    omega
  · rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,u,z⟩
    simp only [endSlots, mem_cons, not_mem_nil, or_false, Set.mem_prod, Cyclic.ends,
      Set.mem_setOf_eq, rowKey, Prod.mk.injEq, Cyclic.first, Cyclic.mem_interval] at *
    omega
  · exact fun _ hp => ⟨hp.1,hp.2.1⟩

def both (p : Key) : List Link := [(p.1,p.2,false),(p.1,p.2,true)]

private theorem all_links (a l : ℕ) :
    Enumerates (((ids a l).flatMap (ySlots l)).flatMap both)
      (Cyclic.first a ×ˢ Cyclic.edges l) := by
  refine enumerate_rows (all_y a l) _ (fun e => (e.1,e.2.1)) _ ?_ ?_ ?_
  · intro p _
    simp [both]
  · rintro ⟨x,p⟩ ⟨hx,hp⟩ ⟨y,q,b⟩
    constructor
    · intro he
      rcases mem_cons.mp he with he | he
      · cases he
        exact ⟨⟨hx,hp,trivial⟩, rfl⟩
      · rw [mem_singleton] at he
        cases he
        exact ⟨⟨hx,hp,trivial⟩, rfl⟩
    · rintro ⟨_,he⟩
      change (y,q) = (x,p) at he
      cases he
      cases b <;> simp [both]
  · exact fun _ he => ⟨he.1,he.2.1⟩

def X (d : ℤ) (p : Key) := (Cyclic.interX d p).toNat
def Y (d : ℤ) (p : Key) := (Cyclic.interY d p).toNat
def paid (d : ℤ) (e : Link) := X d (e.1,Cyclic.neighbor e.2) + Y d (e.1,e.2.1)

def zig (d x t z : ℤ) : ℕ → Path
  | 0 => Path.stop (X d (x,t,z))
  | n+1 => Path.step (X d (x,t,z)) (Y d (x,t,z)) (zig d x t (z+1) n)

section
variable (d x t z : ℤ) (n : ℕ)

theorem zig_first : (zig d x t z n).first = X d (x,t,z) := by
  cases n <;> rfl

theorem zig_last : (zig d x t z n).last = X d (x,t,z+n) := by
  induction n generalizing z with
  | zero => simp [zig, Path.last]
  | succ n ih =>
    rw [zig, Path.last, ih, show z+1+(n : ℤ) = z+↑(n+1 : ℕ) by omega]

theorem zig_length : (zig d x t z n).edges.length = 2*n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [zig, Path.edges, length_cons, length_cons, ih]
    omega

theorem zig_x : (zig d x t z n).xs = (slots x t z (n+1)).map (X d) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [zig, Path.xs, slots, map_cons, ih]

theorem zig_y : (zig d x t z n).ys = (slots x t z n).map (Y d) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [zig, Path.ys, slots, map_cons, ih]

theorem zig_paid :
    (zig d x t z n).sums = ((slots x t z n).flatMap both).map (paid d) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [zig, Path.sums_step, zig_first, slots, flatMap_cons, map_append, ih]
    rfl

end

def path (d l : ℤ) (i : ID) := zig d i.1 i.2 (i.2+1-l) (rowSize l i.2)

def family (d l : ℕ) := (ids (2*d+1) l).map (path d l)

theorem family_count (d l : ℕ) : (family d l).length = (2*d+1)*l := by
  simp [family, ids, length_product]

theorem family_lengths (d l : ℕ) (p : Path) (hp : p ∈ family d l) :
    2 ≤ p.edges.length ∧ p.edges.length ≤ 4*l-2 := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
  have ht := ((id_list (2*d+1) l).mem _ |>.mp hi).2
  simp only [Cyclic.first, Cyclic.mem_interval] at ht
  rw [path, zig_length, rowSize]
  omega

theorem family_tips (d l : ℕ) :
    (family d l).flatMap tips = ((ids (2*d+1) l).flatMap (endSlots l)).map (X d) := by
  rw [family, flatMap_map, map_flatMap]
  apply flatMap_congr
  intro i hi
  have ht := ((id_list (2*d+1) l).mem _ |>.mp hi).2
  simp only [Cyclic.first, Cyclic.mem_interval] at ht
  have eq : i.2+1-l+↑(rowSize l i.2) = (l : ℤ)-i.2 := by unfold rowSize; omega
  rw [tips, path, zig_first, zig_last, eq]
  rfl

private theorem cast_x {d l : ℕ} (hl : 0 < l) (i : Key)
    (hi : i ∈ Cyclic.first (↑(2*d+1 : ℕ)) ×ˢ Cyclic.xs l) :
    (X d i : ℤ) = Cyclic.interX d i := by
  rw [X, Int.toNat_of_nonneg]
  have h := Cyclic.squares (show 0 ≤ (d : ℤ) by omega) (show 0 < (l : ℤ) by omega)
  rw [show (↑(2*d+1 : ℕ) : ℤ) = 2*↑d+1 by omega] at hi
  exact (h.1.mapsTo hi).1

private theorem cast_y {d l : ℕ} (hl : 0 < l) (i : Key)
    (hi : i ∈ Cyclic.first (↑(2*d+1 : ℕ)) ×ˢ Cyclic.ys l) :
    (Y d i : ℤ) = Cyclic.interY d i := by
  rw [Y, Int.toNat_of_nonneg]
  have h := Cyclic.squares (show 0 ≤ (d : ℤ) by omega) (show 0 < (l : ℤ) by omega)
  rw [show (↑(2*d+1 : ℕ) : ℤ) = 2*↑d+1 by omega] at hi
  exact (h.2.1.mapsTo hi).1

/-- The square supplies a starting cover on the actual lists of positions,
with every endpoint and payment enumerated for use in subsequent layers. -/
theorem square_paths (d l : ℕ) (hl : 0 < l) :
    let a := 2*d+1
    let b := a*l*l
    let q := a*l
    Covers (family d l) (range (b+q)) (range b) (interval d (2*b)) (interval (b-q) (2*q)) := by
  intro a b q
  have ha : (a : ℤ) = 2*(d : ℤ)+1 := by unfold a; omega
  have hb : (b : ℤ) = (2*(d : ℤ)+1)*l*l := by unfold b; rw [Nat.cast_mul, Nat.cast_mul, ha]
  have hq : (q : ℤ) = (2*(d : ℤ)+1)*l := by unfold q; rw [Nat.cast_mul, ha]
  have hqb : q ≤ b := Nat.le_mul_of_pos_right _ hl
  obtain ⟨hx,hy,hz,hm⟩ := Cyclic.squares (show 0 ≤ (d : ℤ) by omega) (show 0 < (l : ℤ) by omega)
  rw [← ha] at hx hy hz hm
  constructor
  · rw [family, flatMap_map, ← interval_zero]
    have k := rank_perm (all_x a l) hx 0 (b+q) (by omega) (by rw [ha]; omega)
      (X d) (cast_x hl)
    rw [map_flatMap] at k
    simpa only [path, zig_x, xSlots] using k
  · rw [family, flatMap_map, ← interval_zero]
    have k := rank_perm (all_y a l) hy 0 b (by omega) (by rw [ha]; omega) (Y d) (cast_y hl)
    rw [map_flatMap] at k
    simpa only [path, zig_y, ySlots] using k
  · rw [family, flatMap_map]
    have k := rank_perm (all_links a l) hz d (2*b) rfl (by rw [ha]; omega)
      (paid d) (by
        intro e he
        rw [paid, Nat.cast_add, cast_x hl _ ⟨he.1,Cyclic.neighbor_maps _ he.2⟩,
          cast_y hl _ ⟨he.1,he.2.1⟩]
        rfl)
    rw [flatMap_assoc, map_flatMap] at k
    simpa only [path, zig_paid, ySlots] using k
  · rw [family_tips]
    refine rank_perm (all_ends a l) hm _ _ (by rw [ha]; omega) (by rw [ha]; omega) _ ?_
    intro i hi
    have := (hm.mapsTo hi).1
    rw [X, Int.toNat_of_nonneg]
    rw [← ha] at hb hq
    omega

#print axioms square_paths
#print axioms family_lengths

end Initial
end Cut.Opening
