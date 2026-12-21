import Cut.LayerMatch

/-!
Dividing the layer sums in Section 6. The upper half can have omissions.
The choice of the replacement values uses only an explicit count of
available integers near the required mean.
-/

namespace Cut.Opening
open List Exchange

private theorem last_pair {m r target : ℕ} (hm : 2*r ≤ m)
    (lo : 2*m ≤ target+r) (hi : target ≤ 2*m+r)
    (F : Finset ℕ) (bound : ∀ i ∈ F, m ≤ i+r ∧ i ≤ m+r)
    (size : 3*r+2 < 2*F.card) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ x+y = target := by
  let G := F.image (fun i => target-i)
  have hc : G.card = F.card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy he
    have := bound x hx
    have := bound y hy
    dsimp only at he
    omega
  let c := min m (target-m)
  have h : F ∪ G ⊆ Finset.Icc (c-r) (c+2*r) := by
    intro x hx
    rw [Finset.mem_Icc]
    unfold c
    rcases Finset.mem_union.mp hx with hx | hx
    · have := bound x hx
      omega
    · obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
      have := bound i hi'
      omega
  have he := Finset.card_union_add_card_inter F G
  have hb := Finset.card_le_card h
  rw [Nat.card_Icc] at hb
  obtain ⟨x,hx,hne⟩ := Finset.exists_mem_ne (show 1 < (F ∩ G).card by omega) (target/2)
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx'
  have := bound y hy
  exact ⟨_, hx, y, hy, by omega, by omega⟩

/-- Select k distinct entries of an interval, allowing a discrepancy
of r from k*m. The final two entries resolve that discrepancy exactly. -/
theorem sum_choices {m r k target : ℕ} (hm : 2*r ≤ m) (hk : 2 ≤ k)
    (lo : k*m ≤ target+r) (hi : target ≤ k*m+r)
    (F : Finset ℕ) (bound : ∀ i ∈ F, m ≤ i+r ∧ i ≤ m+r)
    (size : 3*r+2+2*k ≤ 2*F.card) :
    ∃ xs : List ℕ, xs.Nodup ∧ (∀ x ∈ xs, x ∈ F) ∧ xs.length = k ∧ xs.sum = target := by
  induction k, hk using Nat.le_induction generalizing target F with
  | base =>
    obtain ⟨x,hx,y,hy,ne,he⟩ := last_pair hm lo hi F bound (by omega)
    exact ⟨[x,y], by simp [ne], by simp [hx,hy], rfl, by simpa using he⟩
  | succ k hk ih =>
    rw [Nat.succ_mul] at lo hi
    have pick : ∃ x ∈ F, k*m+x ≤ target+r ∧ target ≤ k*m+x+r := by
      by_cases hg : k*m+m ≤ target
      · obtain ⟨x,hx,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (Finset.Icc (m-r) m).card < F.card by rw [Nat.card_Icc]; omega)
        rw [Finset.mem_Icc] at hout
        have := bound x hx
        exact ⟨x,hx,by omega,by omega⟩
      · obtain ⟨x,hx,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (Finset.Icc m (m+r)).card < F.card by rw [Nat.card_Icc]; omega)
        rw [Finset.mem_Icc] at hout
        have := bound x hx
        exact ⟨x,hx,by omega,by omega⟩
    obtain ⟨x,hx,hx₁,hx₂⟩ := pick
    have hkm : 2*m ≤ k*m := Nat.mul_le_mul_right _ hk
    have hx' := bound x hx
    obtain ⟨xs,hn,hs,hl,ht⟩ := ih (target := target-x) (by omega) (by omega) (F.erase x)
      (fun i h => bound i (Finset.mem_erase.mp h).2)
      (by rw [Finset.card_erase_of_mem hx]; omega)
    refine ⟨x :: xs, nodup_cons.mpr ⟨?_,hn⟩, ?_, by rw [length_cons,hl], ?_⟩
    · exact fun h => (Finset.mem_erase.mp (hs x h)).1 rfl
    · intro i h
      rcases mem_cons.mp h with rfl | h
      · exact hx
      · exact (Finset.mem_erase.mp (hs i h)).2
    · rw [sum_cons, ht]; omega

private theorem separate_list {xs pool : List ℕ} (h : xs.Nodup) (hs : xs ⊆ pool) :
    ∃ rem, pool.Perm (xs ++ rem) := by
  obtain ⟨mid,hm,hm'⟩ := subperm_of_subset h hs
  obtain ⟨rem,hh⟩ := hm'.exists_perm_append
  exact ⟨rem, hh.trans (hm.append_right _)⟩

/-- The selected lower sums are listed in moved and the others in keep.
F is a dense set of upper sums near m, all also close enough to the lower
center. The lower total may differ by r from keep.sum + moved.length*m. -/
structure Swap (n a b c m r : ℕ) (first y second keep moved upper : List ℕ)
    (F : Finset ℕ) : Prop where
  lowerShape : Shape n a b first y (keep ++ moved)
  upperShape : Shape n b c y second upper
  clean : (keep ++ moved ++ upper).Nodup
  canMove : Near n (b+c) moved
  supply : ∀ i ∈ F, i ∈ upper ∧ i ≤ a+b+n ∧ a+b ≤ i+n
  close : ∀ i ∈ F, m ≤ i+r ∧ i ≤ m+r
  density : 3*r+2+2*moved.length ≤ 2*F.card
  positive : 2*r ≤ m
  many : 2 ≤ moved.length
  lo : keep.sum + moved.length*m ≤ first.sum+y.sum+r
  hi : first.sum+y.sum ≤ keep.sum + moved.length*m+r

theorem Swap.divide {n a b c m r : ℕ} {first y second keep moved upper : List ℕ}
    {F : Finset ℕ} (h : Swap n a b c m r first y second keep moved upper F) :
    ∃ lower higher,
      (lower ++ higher).Perm (keep ++ moved ++ upper) ∧ higher.length = upper.length ∧
      Request n a b first y lower ∧ Shape n b c y second higher := by
  have hm := Nat.mul_le_mul_right m h.many
  have hpos := h.positive
  have hlo := h.lo
  have hhi := h.hi
  obtain ⟨xs,hn,hs,hl,ht⟩ := sum_choices h.positive h.many
    (target := first.sum+y.sum-keep.sum) (by omega) (by omega) F h.close h.density
  obtain ⟨rem,hpool⟩ := separate_list hn (pool := upper) (fun _ hx => (h.supply _ (hs _ hx)).1)
  have he : (keep ++ xs ++ (moved ++ rem)).Perm (keep ++ moved ++ upper) := by
    refine Perm.trans ?_ (hpool.symm.append_left _)
    simp only [append_assoc]
    exact (perm_append_comm_assoc _ _ _).append_left _
  have hd := he.symm.nodup h.clean
  have hh : (moved ++ rem).length = upper.length := by
    rw [hpool.length_eq, length_append, length_append, hl]
  refine ⟨keep ++ xs, moved ++ rem, he, hh, ?_, ?_⟩
  · have s := h.lowerShape
    refine ⟨⟨s.xDistinct, s.yDistinct, hd.of_append_left, s.xy, ?_, s.xNear, s.yNear, ?_⟩, ?_⟩
    · rw [s.xz, length_append, length_append, hl]
    · intro i hi
      rcases mem_append.mp hi with hi | hi
      · exact s.zNear _ (mem_append_left _ hi)
      · exact (h.supply _ (hs _ hi)).2
    · rw [sum_append, ht]
      omega
  · have s := h.upperShape
    refine ⟨s.xDistinct, s.yDistinct, hd.of_append_right, s.xy, s.xz.trans hh.symm,
      s.xNear, s.yNear, ?_⟩
    intro i hi
    rcases mem_append.mp hi with hi | hi
    · exact h.canMove _ hi
    · exact s.zNear _ (hpool.symm.subset (mem_append_right _ hi))

/-- The complete transition uses a single target moment. The hypotheses
on the initial split concern rank ranges and the size of the exchange,
without requiring a balanced partition or a prescribed private matching. -/
theorem transition {n e a b c m r : ℕ} (oracle : MatchCentered n e)
    {ps rest active : List Path} {ms : List Pairing} {F : Finset ℕ}
    {xs ys sums marks starts D finish y keep moved upper : List ℕ}
    (h : Covers ps xs ys sums marks)
    (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (split : Swap n a b c m r
      (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts ++ D)
      y (D ++ finish) keep moved upper F)
    (target : Moment (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun t => t.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (keep ++ moved ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)))
    (dense : 2*n+1 ≤ (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts).length+e)
    (room : 3*n+1+2*D.length ≤ finish.length+upper.length) :
    ∃ f g, Covers (update rest active ms starts D f g)
      (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun t => t.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (keep ++ moved ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)) := by
  obtain ⟨low,high,hz,hl,one,two⟩ := split.divide
  have he := hz.append_left (sums ++ ms.flatMap Pairing.spent)
  obtain ⟨f,g,out⟩ := match_and_extend oracle h hp one two
    (by unfold Moment at target ⊢; rw [he.sum_eq]; exact target) dense (by rwa [hl])
  exact ⟨f,g,out.x,out.y,out.pay.trans he,out.marked⟩

/-- Statement with fixed bands around the dividing value d. Here k is
the number exchanged and r is the radius used for the last choices. -/
def below (d r i : ℕ) := decide (i+5*r ≤ d ∧ d ≤ i+6*r)

def available (upper : List ℕ) (m r : ℕ) :=
  upper.toFinset.filter (fun i => m ≤ i+r ∧ i ≤ m+r)

structure Bands (n a b c d r k loss : ℕ) (first y second lower upper : List ℕ) : Prop where
  lowerShape : Shape n a b first y lower
  upperShape : Shape n b c y second upper
  clean : (lower ++ upper).Nodup
  many : 2 ≤ k
  small : 2*k+2*loss ≤ r
  low : lower.sum + 9*(k*r) ≤ first.sum+y.sum
  high : first.sum+y.sum ≤ lower.sum + 11*(k*r)
  enough : k ≤ (lower.filter (below d r)).length
  upperCount : ∀ m, d+3*r ≤ m → m ≤ d+6*r → 2*r+1 ≤ (available upper m r).card + loss
  fitsLow : a+b ≤ d+2*r+n ∧ d+7*r ≤ a+b+n
  fitsHigh : b+c+6*r ≤ d+n ∧ d ≤ b+c+n+5*r

private theorem moved_bounds {d r : ℕ} (xs : List ℕ) (h : ∀ i ∈ xs, below d r i) :
    xs.sum + 5*(xs.length*r) ≤ xs.length*d ∧ xs.length*d ≤ xs.sum + 6*(xs.length*r) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h' := ih (fun i hi => h i (mem_cons_of_mem _ hi))
    have hx := h x (mem_cons_self ..)
    simp only [below, decide_eq_true_eq] at hx
    simp only [sum_cons, length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem Bands.choose {n a b c d r k loss : ℕ} {first y second lower upper : List ℕ}
    (h : Bands n a b c d r k loss first y second lower upper) :
    ∃ keep moved m F, lower.Perm (keep ++ moved) ∧
      Swap n a b c m r first y second keep moved upper F := by
  let moved := (lower.filter (below d r)).take k
  have hm : moved.length = k := by
    unfold moved
    rw [length_take, min_eq_left h.enough]
  have had : ∀ i ∈ moved, below d r i := fun i hi =>
    (mem_filter.mp (mem_of_mem_take hi)).2
  have hn : moved.Nodup := (h.lowerShape.zDistinct.filter (below d r)).take
  obtain ⟨keep,hk⟩ := separate_list hn (pool := lower)
    (fun _ hi => (mem_filter.mp (mem_of_mem_take hi)).1)
  have he : lower.Perm (keep ++ moved) := hk.trans perm_append_comm
  have hsum := he.sum_eq
  rw [sum_append] at hsum
  have bounds := moved_bounds moved had
  rw [hm] at bounds
  let T := first.sum+y.sum-keep.sum
  let m := T/k
  have h₁ := h.low
  have h₂ := h.high
  have hn' := h.many
  have hp : 0 < k := by omega
  have hm₁ : d+3*r ≤ m := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_left_comm k 3]
    unfold T
    omega
  have hm₂ : m ≤ d+6*r := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_add, Nat.mul_left_comm k 6]
    unfold T
    omega
  have sh := h.lowerShape
  have shape : Shape n a b first y (keep ++ moved) :=
    ⟨sh.xDistinct, sh.yDistinct, he.nodup sh.zDistinct, sh.xy, sh.xz.trans he.length_eq,
     sh.xNear, sh.yNear, fun _ hi => sh.zNear _ (he.symm.subset hi)⟩
  have hd := h.upperCount _ hm₁ hm₂
  have hs := h.small
  have div : T % k + k*m = T := Nat.mod_add_div T k
  have mod := Nat.mod_lt T hp
  refine ⟨keep,moved,m,available upper m r,he, shape, h.upperShape,
    (he.append_right upper).nodup h.clean, ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · intro i hi
    have := h.fitsHigh
    have hit := had i hi
    simp only [below, decide_eq_true_eq] at hit
    omega
  · intro i hi
    obtain ⟨hu,hw⟩ := Finset.mem_filter.mp hi
    have := h.fitsLow
    exact ⟨mem_toFinset.mp hu, by omega⟩
  · exact fun _ hi => (Finset.mem_filter.mp hi).2
  · omega
  · rw [hm]
    unfold T at div mod
    omega
  · rw [hm]
    unfold T at div mod
    omega

/-- The version with the fixed numerical bands of the paper. -/
theorem transition_bands {n e a b c d r k loss : ℕ} (oracle : MatchCentered n e)
    {ps rest active : List Path} {ms : List Pairing}
    {xs ys sums marks starts D finish y lower upper : List ℕ}
    (h : Covers ps xs ys sums marks)
    (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (bands : Bands n a b c d r k loss
      (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts ++ D)
      y (D ++ finish) lower upper)
    (target : Moment (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun t => t.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (lower ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)))
    (dense : 2*n+1 ≤ (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts).length+e)
    (room : 3*n+1+2*D.length ≤ finish.length+upper.length) :
    ∃ f g, Covers (update rest active ms starts D f g)
      (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun t => t.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (lower ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)) := by
  obtain ⟨keep,moved,m,F,hp',hs⟩ := bands.choose
  have he := (hp'.append_right upper).append_left (sums ++ ms.flatMap Pairing.spent)
  obtain ⟨f,g,out⟩ := transition oracle h hp hs
    (by unfold Moment at target ⊢; rw [← he.sum_eq]; exact target) dense room
  exact ⟨f,g,out.x,out.y,out.pay.trans he.symm,out.marked⟩

#print axioms transition_bands
#print axioms Bands.choose
#print axioms transition
#print axioms sum_choices

end Cut.Opening
