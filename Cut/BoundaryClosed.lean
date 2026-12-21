import Cut.BoundaryLists
import Cut.ScaleHigh

/-!
Closed vertices are recorded at outer depths. Record short lengths
directly, including the zero at the root, and long lengths by deficit.
The translation to relative depths moves the inputs by twice a₀ and
the deficits by four times a₀, still counting in half-units.
-/

namespace Cut.Boundary
open ScaleHigh List

structure Closed (S : ℤ) (xs : List Slot) (ys ds : List ℤ) : Prop where
  realized : Realized S ds
  xs_clean : xs.Nodup
  outer : ∀ w ∈ xs, Outer S w
  xs_even : ∀ w ∈ xs, w.depth%2 = 0
  ys_clean : ys.Nodup
  root : 0 ∈ ys
  short : ∀ j ∈ ys, 0 ≤ j ∧ j ≤ 2*R S
  ys_even : ∀ j ∈ ys, j%2 = 0

def relative (S : ℤ) (w : Slot) : Slot := ⟨w.high,w.depth-2*a0 S⟩
def long (S : ℤ) (j : ℤ) : Slot := ⟨true,j-4*a0 S⟩
def short (j : ℤ) : Slot := ⟨false,j⟩

def takeInput (S : ℤ) (l : Leaf) := relative S l.input
def takeOutput (S : ℤ) (l : Leaf) := long S l.deficit

def unused (xs used : List Slot) := xs.filter (· ∉ used)

variable {S P : ℤ} {w : Slot} {xs ss : List Slot} {ys ds : List ℤ} {rs rows : List Leaf}

theorem mem_unused {used : List Slot} : w ∈ unused xs used ↔ w ∈ xs ∧ w ∉ used := by
  simp [unused]

theorem unused_partition {used : List Slot} (a : xs.Nodup)
    (b : used.Nodup) (sub : used ⊆ xs) : (unused xs used ++ used).Perm xs := by
  have p := filter_append_perm (· ∉ used) xs
  refine Perm.trans ?_ p
  apply Perm.append_left
  apply (perm_ext_iff_of_nodup b (a.filter _)).mpr
  intro i
  simp only [mem_filter]
  by_cases h : i ∈ used
  · simp [h,sub h]
  · simp [h]

theorem relative_inj (S : ℤ) : Function.Injective (relative S) := by
  rintro ⟨b,i⟩ ⟨c,j⟩
  simp [relative]

theorem long_inj (S : ℤ) : Function.Injective (long S) := by
  intro i j
  simp [long]

theorem short_inj : Function.Injective short := fun _ _ h => congrArg Slot.depth h

theorem relative_label (S P : ℤ) (w : Slot) :
    2*a0 S + (relative S w).label (2*Q0 P S) = w.label (2*P) := by
  simp only [relative,Slot.label,Q0]
  split <;> omega

theorem long_label (S P j : ℤ) : (long S j).label (2*Q0 P S) = 2*P-j := by
  simp [long,Slot.label,Q0]
  omega

theorem short_label (P j : ℤ) : (short j).label P = j := by simp [short,Slot.label]

theorem mem_relative (a : Large S) (lo : 0 ≤ w.depth) (hi : w.depth ≤ 2*R S) :
    relative S w ∈ inputs S := by
  have := a.room
  rw [mem_inputs]
  simp only [relative]
  omega

theorem long_interval (S : ℤ) :
    ((Finset.Icc 0 (3*T S)).toList.map (long S)).Perm (highs S) := by
  apply (perm_ext_iff_of_nodup ((Finset.nodup_toList _).map (long_inj S))
    (side_nodup ..)).mpr
  rintro ⟨b,j⟩
  have cut := depth_cut 0 S
  unfold Q0 at cut
  rw [mem_map,mem_side]
  simp only [long,Slot.mk.injEq,Finset.mem_toList,Finset.mem_Icc]
  constructor
  · rintro ⟨i,h,rfl,rfl⟩
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,h⟩
    exact ⟨j+4*a0 S,by omega,rfl,by omega⟩

theorem long_partition (p : Plan S ss rows) (e : Realized S ds) :
    ((cancel rows ds).map (takeOutput S) ++ ds.map (long S)).Perm (highs S) := by
  have h := (p.cancel_paid e).map (long S)
  rw [map_append,map_map] at h
  exact h.trans (long_interval S)

theorem Closed.input_clean (c : Closed S xs ys ds) (p : Plan S ss rows) (sub : rs <+ rows) :
    (xs.map (relative S) ++ rs.map (takeInput S)).Nodup := by
  have nd : (rs.map (takeInput S)).Nodup := by
    have := ((sub.map Leaf.input).nodup p.labels).map (relative_inj S)
    rw [map_map] at this
    exact this
  refine nodup_append.mpr ⟨c.xs_clean.map (relative_inj _),nd,?_⟩
  intro i hi j hj eq
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hj
  have e : w = l.input := relative_inj S eq
  exact p.outer_free (sub.subset hl) (e ▸ c.outer w hw)

theorem Closed.input_sub (c : Closed S xs ys ds) (p : Plan S ss rows) (sub : rs <+ rows) :
    xs.map (relative S) ++ rs.map (takeInput S) ⊆ inputs S := by
  intro w hw
  rcases mem_append.mp hw with hx|hl
  · obtain ⟨x,hit,rfl⟩ := mem_map.mp hx
    obtain ⟨lo,_,hi⟩ := (c.outer _ hit).fit p.large
    exact mem_relative p.large lo hi.le
  · obtain ⟨l,hit,rfl⟩ := mem_map.mp hl
    obtain ⟨lo,_,hi⟩ := (p.bounds _ (sub.subset hit)).boundary p.large
    exact mem_relative p.large lo.le hi.le

theorem Closed.short_sub (c : Closed S xs ys ds) : ys.map Boundary.short ⊆ lows S := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
  exact mem_lows.mpr ⟨rfl,c.short _ hj⟩

theorem Closed.short_missing (c : Closed S xs ys ds)
    (hw : w ∈ unused (lows S) (ys.map Boundary.short)) :
    w.high = false ∧ 1 ≤ w.depth ∧ w.depth ≤ 2*R S := by
  obtain ⟨mem,miss⟩ := mem_unused.mp hw
  obtain ⟨b,lo,hi⟩ := mem_lows.mp mem
  refine ⟨b,?_,hi⟩
  by_contra! h
  have eq : Boundary.short 0 = w := by
    cases w
    simp only [Boundary.short,Slot.mk.injEq] at b lo h ⊢
    exact ⟨b.symm,by omega⟩
  exact miss (mem_map.mpr ⟨_,c.root,eq⟩)

#print axioms long_partition
#print axioms Closed.input_clean
#print axioms Closed.short_missing

end Cut.Boundary
