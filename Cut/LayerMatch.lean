import Cut.Opening
import Cut.Routing
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Applying two interval matches in Section 6. The matching theorem for dense
intervals is an explicit hypothesis. Private marks are selected here before
the second application. Absolute ranks are natural numbers and the two
centers can be different in the two applications.
-/

namespace Cut.Opening
open List Exchange

def Near (n c : ℕ) (s : List ℕ) := ∀ x ∈ s, x ≤ c+n ∧ c ≤ x+n

/-- Subtract a and b on the position lists, then subtract a+b and negate
on the sum list. The total condition says that these three lists sum to zero. -/
structure Shape (n a b : ℕ) (xs ys zs : List ℕ) : Prop where
  xDistinct : xs.Nodup
  yDistinct : ys.Nodup
  zDistinct : zs.Nodup
  xy : xs.length = ys.length
  xz : xs.length = zs.length
  xNear : Near n a xs
  yNear : Near n b ys
  zNear : Near n (a+b) zs

structure Request (n a b : ℕ) (xs ys zs : List ℕ) : Prop extends Shape n a b xs ys zs where
  total : xs.sum + ys.sum = zs.sum

structure Single (xs ys zs : List ℕ) (f : ℕ → ℕ) : Prop where
  matched : (xs.map f).Perm ys
  paid : (xs.map (fun x => x+f x)).Perm zs

/-- The instance of interval matching needed for radius n and at most
e omissions in each of the three integer intervals. -/
def MatchAt (n e : ℕ) : Prop :=
  ∀ (a b : ℕ) (xs ys zs : List ℕ), Request n a b xs ys zs →
    2*n+1 ≤ xs.length + e → ∃ f, Single xs ys zs f

private def recenter (a i : ℕ) := (i : ℤ) - a

private def flipSum (c i : ℕ) := (c : ℤ) - i

private theorem centered_list {xs : List ℕ} {a n : ℕ} (h : Near n a xs) (hd : xs.Nodup) :
    Centered n (xs.map (recenter a)) := by
  refine ⟨hd.map ?_, ?_⟩
  · intro i j he
    unfold recenter at he
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    have := h i hi
    unfold recenter
    omega

private theorem centered_sums {xs : List ℕ} {a n : ℕ} (h : Near n a xs) (hd : xs.Nodup) :
    Centered n (xs.map (flipSum a)) := by
  refine ⟨hd.map ?_, ?_⟩
  · intro i j he
    unfold flipSum at he
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    have := h i hi
    unfold flipSum
    omega

private theorem shifted_total (xs : List ℕ) (a : ℕ) :
    (xs.map (recenter a)).sum + (↑(xs.length*a) : ℤ) = xs.sum ∧
    (xs.map (flipSum a)).sum + (xs.sum : ℤ) = (↑(xs.length*a) : ℤ) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [map_cons, sum_cons, length_cons, Nat.succ_mul, recenter, flipSum]
    omega

/-- This is the same centered matching theorem used in Section 8, now
with the two independent origins needed for the opening layers. -/
theorem matchAt_of_centered {n e : ℕ} (oracle : MatchCentered n e) : MatchAt n e := by
  intro a b xs ys zs h dense
  have bal : (xs.map (recenter a)).sum + (ys.map (recenter b)).sum +
      (zs.map (flipSum (a+b))).sum = 0 := by
    have hx := (shifted_total xs a).1
    have hy := (shifted_total ys b).1
    have hz := (shifted_total zs (a+b)).2
    rw [← h.xy] at hy
    rw [← h.xz, Nat.mul_add] at hz
    have := h.total
    omega
  obtain ⟨w, hw, hw'⟩ := oracle _ _ _ (centered_list h.xNear h.xDistinct)
    (centered_list h.yNear h.yDistinct) (centered_sums h.zNear h.zDistinct)
    (by simpa only [length_map] using h.xy) (by simpa only [length_map] using h.xz)
    (by simpa only [length_map] using dense) bal
  let f := fun i : ℕ => (w (recenter a i) + b).toNat
  refine ⟨f, ?_, ?_⟩
  · have k := hw.map (fun v => (v + (b : ℤ)).toNat)
    simp only [map_map, Function.comp_def, recenter, Int.sub_add_cancel, Int.toNat_natCast] at k
    exact k.trans (Perm.of_eq (map_id ys))
  · have k := hw'.map (fun v => ((↑(a+b : ℕ) : ℤ) - v).toNat)
    simp only [map_map, Function.comp_def] at k
    refine Perm.trans (Perm.of_eq ?_) (k.trans (Perm.of_eq ?_))
    · apply map_congr_left
      intro i hi
      have hm := hw.subset (mem_map.mpr ⟨recenter a i, mem_map.mpr ⟨i,hi,rfl⟩, rfl⟩)
      obtain ⟨j,_,hj⟩ := mem_map.mp hm
      unfold f
      rw [← hj]
      unfold recenter
      omega
    · conv_rhs => rw [← map_id zs]
      apply map_congr_left
      intro i _
      unfold flipSum id
      omega

namespace Request
variable {n a b : ℕ} {xs ys zs : List ℕ}

theorem perm {x y z : List ℕ} (h : Request n a b xs ys zs)
    (hx : xs.Perm x) (hy : ys.Perm y) (hz : zs.Perm z) : Request n a b x y z := by
  refine ⟨⟨hx.nodup h.xDistinct, hy.nodup h.yDistinct, hz.nodup h.zDistinct,
    hx.length_eq.symm.trans (h.xy.trans hy.length_eq),
    hx.length_eq.symm.trans (h.xz.trans hz.length_eq),
    fun _ hu => h.xNear _ (hx.symm.subset hu), fun _ hu => h.yNear _ (hy.symm.subset hu),
    fun _ hu => h.zNear _ (hz.symm.subset hu)⟩, ?_⟩
  rw [← hx.sum_eq, ← hy.sum_eq, ← hz.sum_eq, h.total]

theorem tail {x y : ℕ} (h : Request n a b (x :: xs) (y :: ys) ((x+y) :: zs)) :
    Request n a b xs ys zs := by
  refine ⟨⟨(nodup_cons.mp h.xDistinct).2, (nodup_cons.mp h.yDistinct).2,
    (nodup_cons.mp h.zDistinct).2, Nat.succ.inj h.xy, Nat.succ.inj h.xz,
    fun _ hu => h.xNear _ (mem_cons_of_mem _ hu), fun _ hu => h.yNear _ (mem_cons_of_mem _ hu),
    fun _ hu => h.zNear _ (mem_cons_of_mem _ hu)⟩, ?_⟩
  have ht := h.total
  simp only [sum_cons] at ht
  omega

end Request

/-- The two translated intervals have a common subinterval of at least
n+1 integers. Their union has room for at most 3n+1 integers. -/
theorem private_choice {a b n x : ℕ} {ys zs : List ℕ}
    (hx : x ≤ a+n ∧ a ≤ x+n) (hy : Near n b ys) (hz : Near n (a+b) zs)
    (hd : ys.Nodup) (he : zs.Nodup) (hc : 3*n+1 < ys.length + zs.length) :
    ∃ y ∈ ys, x+y ∈ zs := by
  let u := ys.toFinset.image (fun y => x+y)
  let v := zs.toFinset
  have hu : u.card = ys.length := by
    unfold u
    rw [Finset.card_image_of_injOn (fun _ _ _ _ heq => Nat.add_left_cancel heq)]
    exact toFinset_card_of_nodup hd
  have hv : v.card = zs.length := toFinset_card_of_nodup he
  let c := min a x + b
  have bound : u ∪ v ⊆ Finset.Icc (c-n) (c+2*n) := by
    intro z h
    rw [Finset.mem_Icc]
    unfold c
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨y,hmem,rfl⟩ := Finset.mem_image.mp h
      have := hy y (mem_toFinset.mp hmem)
      omega
    · have := hz z (mem_toFinset.mp h)
      omega
  have hcard := Finset.card_le_card bound
  rw [Nat.card_Icc] at hcard
  have heq := Finset.card_union_add_card_inter u v
  obtain ⟨z,hz'⟩ := Finset.card_pos.mp (show 0 < (u ∩ v).card by omega)
  obtain ⟨hu',hv'⟩ := Finset.mem_inter.mp hz'
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hu'
  exact ⟨y, mem_toFinset.mp hy', mem_toFinset.mp hv'⟩

private theorem reinsert {xs ys zs : List ℕ} {f : ℕ → ℕ} (h : Single xs ys zs f)
    {x : ℕ} (hx : x ∉ xs) (y : ℕ) :
    Single (x :: xs) (y :: ys) ((x+y) :: zs) (fun i => if i = x then y else f i) := by
  have e (i : ℕ) (hi : i ∈ xs) : i ≠ x := fun eq => hx (eq ▸ hi)
  constructor
  · rw [map_cons, if_pos rfl]
    refine Perm.cons _ (Perm.trans (Perm.of_eq ?_) h.matched)
    exact map_congr_left (fun i hi => if_neg (e i hi))
  · rw [map_cons, if_pos rfl]
    refine Perm.cons _ (Perm.trans (Perm.of_eq ?_) h.paid)
    exact map_congr_left (fun i hi => by rw [if_neg (e i hi)])

/-- Preassign every row of B to a distinct finish mark and a distinct
allowed sum. The rows of A are then matched on the residual lists. -/
theorem private_match {n e a b : ℕ} (oracle : MatchAt n e)
    (A B D F S : List ℕ) (h : Request n a b (B ++ A) (D ++ F) S)
    (dense : 2*n+1 ≤ A.length+e)
    (room : 3*n+1+2*B.length ≤ F.length+S.length) :
    ∃ g, Single (B ++ A) (D ++ F) S g ∧ ∀ x ∈ B, g x ∈ F := by
  induction B generalizing F S with
  | nil =>
    obtain ⟨g,hg⟩ := oracle _ _ _ _ _ h dense
    exact ⟨g,hg,by simp⟩
  | cons x B ih =>
    rw [cons_append] at h ⊢
    rw [length_cons] at room
    have hu := h.xNear x (mem_cons_self ..)
    have hv : Near n b F := fun _ hy => h.yNear _ (mem_append_right _ hy)
    obtain ⟨y,hy,hz⟩ := private_choice hu hv h.zNear h.yDistinct.of_append_right
      h.zDistinct (by omega)
    have hyD : y ∉ D := fun he => disjoint_of_nodup_append h.yDistinct he hy
    have hp : (D ++ F).Perm (y :: (D ++ F.erase y)) := by
      rw [← erase_append_right _ hyD]
      exact perm_cons_erase (mem_append_right _ hy)
    have hq := perm_cons_erase hz
    have h' := (h.perm (Perm.refl _) hp hq).tail
    have room' : 3*n+1+2*B.length ≤ (F.erase y).length + (S.erase (x+y)).length := by
      have vy := (perm_cons_erase hy).length_eq
      have vz := hq.length_eq
      rw [length_cons] at vy vz
      omega
    obtain ⟨g,hg,private'⟩ := ih _ _ h' room'
    have hnx := (nodup_cons.mp h.xDistinct).1
    have hr := reinsert hg hnx y
    refine ⟨_, ⟨hr.matched.trans hp.symm, hr.paid.trans hq.symm⟩, ?_⟩
    intro i hi
    rcases mem_cons.mp hi with rfl | hi
    · simpa using hy
    · have hix : i ≠ x := fun eq => hnx (eq ▸ mem_append_left _ hi)
      rw [if_neg hix]
      exact mem_of_mem_erase (private' i hi)

/-- The second match is indexed by the Y values selected in the first
match. After the private rows are deleted, its remaining size is exactly
the number of source marks. -/
theorem match_layer {n e a b c : ℕ} (oracle : MatchAt n e)
    (src D finish ys low high : List ℕ)
    (one : Request n a b (src ++ D) ys low)
    (two : Request n b c ys (D ++ finish) high)
    (dense : 2*n+1 ≤ src.length+e)
    (room : 3*n+1+2*D.length ≤ finish.length+high.length) :
    ∃ f g, Matches src D finish ys low high f g := by
  obtain ⟨f,hf⟩ := oracle _ _ _ _ _ one (by rw [length_append]; omega)
  have he : (D.map f ++ src.map f).Perm ys := by
    refine perm_append_comm.trans ?_
    rw [← map_append]
    exact hf.matched
  have two' := two.perm he.symm (Perm.refl _) (Perm.refl _)
  obtain ⟨g,hg,hp⟩ := private_match oracle (src.map f) (D.map f) D finish high two'
    (by simpa only [length_map] using dense) (by simpa only [length_map] using room)
  have order := hf.matched.trans he.symm
  have separate : ∀ i ∈ finish, i ∉ D := fun _ h h' =>
    disjoint_of_nodup_append two.yDistinct h' h
  refine ⟨f, g ∘ f, hf.matched, ?_, hf.paid, ?_, separate, ?_⟩
  · rw [← map_map]
    exact (order.map g).trans hg.matched
  · have hs := (order.map (fun x => x+g x)).trans hg.paid
    rw [map_map] at hs
    refine Perm.trans (Perm.of_eq ?_) hs
    exact map_congr_left (fun i _ => Nat.add_comm _ _)
  · intro i hi
    exact separate _ (hp _ (mem_map.mpr ⟨i,hi,rfl⟩))

/-- Boundary moment, using list entries as actual indices. -/
def Moment (xs ys sums marks : List ℕ) :=
  2*xs.sum + 2*ys.sum = sums.sum + marks.sum

theorem path_moment (p : Path) : Moment p.xs p.ys p.sums (tips p) := by
  induction p with
  | stop x =>
    simp [Moment, Path.xs, Path.ys, Path.sums, Path.edges, tips, Path.first, Path.last]
    omega
  | step x y p ih =>
    have e : (Path.step x y p).first = x := rfl
    simp only [Moment, Path.xs, Path.ys, Path.sums_step, tips, e, Path.last, sum_cons,
      sum_append, sum_nil] at *
    omega

theorem path_list_moment (ps : List Path) :
    Moment (ps.flatMap Path.xs) (ps.flatMap Path.ys) (ps.flatMap Path.sums) (ps.flatMap tips) := by
  induction ps with
  | nil => simp [Moment]
  | cons p ps ih =>
    have h := path_moment p
    simp only [Moment, flatMap_cons, sum_append] at *
    omega

theorem Covers.moment {ps : List Path} {xs ys sums marks : List ℕ}
    (h : Covers ps xs ys sums marks) : Moment xs ys sums marks := by
  unfold Moment
  rw [← h.x.sum_eq, ← h.y.sum_eq, ← h.pay.sum_eq, ← h.marked.sum_eq]
  exact path_list_moment ps

/-- Subtract the moment just after the mergers from the target moment.
Once the lower matching is balanced, the upper matching is balanced too. -/
theorem remaining_total {ps rest active : List Path} {ms : List Pairing}
    {xs ys sums marks starts D finish y low high : List ℕ}
    (h : Covers ps xs ys sums marks)
    (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (target : Moment (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun t => t.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (low ++ high))
      (rest.flatMap tips ++ (starts ++ finish)))
    (first : (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts ++ D).sum +
      y.sum = low.sum) : y.sum + (D ++ finish).sum = high.sum := by
  have work := (Covers.identity rest).append
    ((Covers.identity active).append (Pairing.cover ms))
  have before := work.moment
  have hx := ((hp.symm.flatMap_right Path.xs).trans h.x).sum_eq
  have hy := ((hp.symm.flatMap_right Path.ys).trans h.y).sum_eq
  have hz := ((hp.symm.flatMap_right Path.sums).trans h.pay).sum_eq
  simp only [Moment, flatMap_append, sum_append] at hx hy hz target first before ⊢
  omega

/-- Execute the extension from the three available position lists and
the two proposed pieces of the sum list. No private marks need be supplied. -/
theorem match_and_extend {n e a b c : ℕ} (oracle : MatchCentered n e)
    {ps rest active : List Path} {ms : List Pairing}
    {xs ys sums marks starts D finish y low high : List ℕ}
    (h : Covers ps xs ys sums marks)
    (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (one : Request n a b
      (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts ++ D) y low)
    (two : Shape n b c y (D ++ finish) high)
    (target : Moment (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun t => t.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (low ++ high))
      (rest.flatMap tips ++ (starts ++ finish)))
    (dense : 2*n+1 ≤ (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts).length+e)
    (room : 3*n+1+2*D.length ≤ finish.length+high.length) :
    ∃ f g, Covers (update rest active ms starts D f g)
      (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun t => t.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (low ++ high))
      (rest.flatMap tips ++ (starts ++ finish)) := by
  have second : Request n b c y (D ++ finish) high :=
    ⟨two, remaining_total h hp target one.total⟩
  obtain ⟨f,g,hm⟩ := match_layer (matchAt_of_centered oracle) _ _ _ _ _ _ one second dense room
  exact ⟨f,g,adjacent h hp hm⟩

#print axioms matchAt_of_centered
#print axioms match_and_extend
#print axioms private_choice
#print axioms private_match

end Cut.Opening
