import Cut.ReverseMatching

/-!
Applying the same affine transformation to both depth lists
multiplies signed offsets by its slope. Several translations
can therefore be used at once with the same donor.
-/

namespace Cut.Reverse

open ScaleHigh List

def stretch (c z : ℤ) (x : Slot) : Slot := ⟨x.high,c*x.depth+z⟩

def spread (c : ℤ) (zs : List ℤ) (x : Slot) := zs.map (fun z => stretch c z x)

def Link.stretchBy (c z : ℤ) (l : Link) : Link := ⟨stretch c z l.input,stretch c z l.output⟩

def Link.spreadBy (c : ℤ) (zs : List ℤ) (l : Link) := zs.map (fun z => l.stretchBy c z)

variable {c m : ℤ} {r : ℕ} {xs ys : List Slot} {rs : List Link}

theorem stretch_inj (nz : c ≠ 0) : Function.Injective (stretch c 0) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ e
  simpa [stretch,nz] using e

theorem Link.stretch_donor (c z : ℤ) (l : Link) :
    (l.stretchBy c z).donor = stretch c 0 l.donor := by
  simp only [stretchBy,donor,stretch,Slot.mk.injEq,true_and]
  split <;> simp [mul_sub]

theorem spread_input (c : ℤ) (zs : List ℤ) (rs : List Link) :
    (rs.flatMap (Link.spreadBy c zs)).map Link.input =
      (rs.map Link.input).flatMap (spread c zs) := by
  induction rs with
  | nil => rfl
  | cons l rs ih =>
    rw [flatMap_cons,map_append,ih,map_cons,flatMap_cons]
    simp [Link.spreadBy,Link.stretchBy,spread,Function.comp_def]

theorem spread_output (c : ℤ) (zs : List ℤ) (rs : List Link) :
    (rs.flatMap (Link.spreadBy c zs)).map Link.output =
      (rs.map Link.output).flatMap (spread c zs) := by
  induction rs with
  | nil => rfl
  | cons l rs ih =>
    rw [flatMap_cons,map_append,ih,map_cons,flatMap_cons]
    simp [Link.spreadBy,Link.stretchBy,spread,Function.comp_def]

theorem side_append (us vs : List Link) (w : Slot) (s : Bool) :
    sideCost (us ++ vs) w s = sideCost us w s + sideCost vs w s := by
  simp [sideCost]

theorem side_spread (c : ℤ) (zs : List ℤ) (rs : List Link) (w : Slot) (s : Bool) :
    sideCost (rs.flatMap (Link.spreadBy c zs)) w s =
      zs.length * (rs.filter (fun l => l.input.high == s && stretch c 0 l.donor == w)).length := by
  have one (l : Link) : sideCost (l.spreadBy c zs) w s =
      if l.input.high == s && stretch c 0 l.donor == w then zs.length else 0 := by
    induction zs with
    | nil => simp [sideCost,Link.spreadBy]
    | cons z zs ih =>
      have e : (l.stretchBy c z).input.high = l.input.high := rfl
      unfold sideCost Link.spreadBy at *
      rw [map_cons,filter_cons,e,Link.stretch_donor,length_cons]
      split <;> simp_all
  induction rs with
  | nil => simp [sideCost]
  | cons l rs ih =>
    rw [flatMap_cons,side_append,one,ih,filter_cons]
    split <;> simp [Nat.mul_add,Nat.add_comm]

theorem Matching.spreadBy (h : Matching xs ys rs m r) (pos : 0 < c) (zs : List ℤ) :
    Matching (xs.flatMap (spread c zs)) (ys.flatMap (spread c zs))
      (rs.flatMap (Link.spreadBy c zs)) (c*m) (zs.length*r) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [spread_input]
    exact h.inputs.flatMap_right _
  · rw [spread_output]
    exact h.outputs.flatMap_right _
  · intro l hl
    obtain ⟨t,ht,mem⟩ := mem_flatMap.mp hl
    obtain ⟨z,_,rfl⟩ := mem_map.mp mem
    rw [Link.stretch_donor]
    simp only [stretch,add_zero]
    obtain ⟨lo,hi⟩ := h.range t ht
    rw [← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left lo pos.le,mul_le_mul_of_nonneg_left hi pos.le⟩
  intro w s
  rw [side_spread]
  apply Nat.mul_le_mul_left
  by_cases hit : ∃ v, stretch c 0 v = w
  · obtain ⟨v,rfl⟩ := hit
    have eq (l : Link) : (stretch c 0 l.donor == stretch c 0 v) = (l.donor == v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,(stretch_inj pos.ne').eq_iff]
    simp_rw [eq]
    exact h.bound v s
  have miss (l : Link) : stretch c 0 l.donor ≠ w := fun e => hit ⟨_,e⟩
  rw [filter_eq_nil_iff.mpr (fun l _ => by simp [miss l])]
  exact Nat.zero_le _

theorem Matching.append {us vs : List Slot} {ts : List Link} {n : ℕ}
    (h : Matching xs ys rs m r) (g : Matching us vs ts m n) :
    Matching (xs ++ us) (ys ++ vs) (rs ++ ts) m (r+n) := by
  refine ⟨?_,?_,forall_mem_append.mpr ⟨h.range,g.range⟩,?_⟩
  · rw [map_append]
    exact h.inputs.append g.inputs
  · rw [map_append]
    exact h.outputs.append g.outputs
  intro w s
  rw [side_append]
  exact Nat.add_le_add (h.bound w s) (g.bound w s)

#print axioms Matching.spreadBy

end Cut.Reverse
