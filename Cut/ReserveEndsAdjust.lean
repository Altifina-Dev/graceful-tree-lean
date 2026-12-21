import Cut.ReserveEndsProfile

/-!
Deleting the two positions and two payments per resting end preserves
all early cutoffs. At the final cutoff we reduce the free Y count but
keep the path count. Resting ends account for the difference between
twice the path count and the number of unreserved marks.
-/

namespace Cut.Opening.Prepare.Rest
open List Exchange Schedule

def trim (G : Goal) (xs : List ℕ) (f g : ℕ → ℕ) : Goal :=
  ⟨unused G.x (xs.map g), unused G.y (xs.map f),
   unused G.sums (xs.map (fun x => x+f x) ++ xs.map (fun x => g x+f x)),
   unused G.marks (xs.map g)⟩

def adjust (j : Cutoff) (m : ℕ) : Cutoff := {j with b := j.b-m}

structure Removed (G : Goal) (xs : List ℕ) (f g : ℕ → ℕ) : Prop where
  x : ((trim G xs f g).x ++ xs.map g).Perm G.x
  y : ((trim G xs f g).y ++ xs.map f).Perm G.y
  sums : ((trim G xs f g).sums ++
    (xs.map (fun x => x+f x) ++ xs.map (fun x => g x+f x))).Perm G.sums
  marks : ((trim G xs f g).marks ++ xs.map g).Perm G.marks

variable {G : Goal} {F k : ℕ} {xs : List ℕ} {f g : ℕ → ℕ} {i j : Cutoff}

theorem trim_simple (hg : G.simple) : (trim G xs f g).simple :=
  ⟨hg.1.filter _,hg.2.1.filter _,hg.2.2.1.filter _,hg.2.2.2.filter _⟩

theorem trim_sorted (h : Sorted G) : Sorted (trim G xs f g) :=
  ⟨h.x.filter _,h.y.filter _,h.z.filter _⟩

private theorem remove_perm {as bs : List ℕ} (a : as.Nodup) (b : bs.Nodup) (sub : bs ⊆ as) :
    (unused as bs ++ bs).Perm as := by
  have p := filter_append_perm (· ∉ bs) as
  apply Perm.trans (Perm.append_left _ ?_) p
  apply (perm_ext_iff_of_nodup b (a.filter _)).mpr
  intro i
  simp
  exact fun hi => sub hi

theorem Reserved.perms (r : Reserved G F k xs f g) (hg : G.simple)
    (sub : G.marks ⊆ G.x) : Removed G xs f g :=
  ⟨remove_perm hg.1 r.markNodup (fun _ hi => sub (r.markSub hi)),
   remove_perm hg.2.1 r.yNodup r.ySub,remove_perm hg.2.2.1 r.sumNodup r.sumSub,
   remove_perm hg.2.2.2 r.markNodup r.markSub⟩

private theorem keep_take {as bs : List ℕ} {m : ℕ}
    (size : (as.take m).length = m) (out : ∀ v ∈ as.take m, v ∉ bs) :
    (unused as bs).take m = as.take m := by
  have left : unused (as.take m) bs = as.take m :=
    filter_eq_self.mpr (fun v hv => decide_eq_true (out v hv))
  have split : unused as bs = as.take m ++ unused (as.drop m) bs := by
    conv => lhs; arg 1; rw [← take_append_drop m as]
    unfold unused at left ⊢
    rw [filter_append,left]
  rw [split,take_append_of_le_length size.ge,take_take,Nat.min_self]

/-- At or before a quarter of the terminal coordinate, no entry of
any of the three prefixes is spent on the resting ends. -/
theorem Reserved.site_eq (r : Reserved G F k xs f g) (deep : 100*k ≤ F)
    (early : 4*i.t ≤ F) (width : 2*i.w ≤ i.t) (hr : Prefix (i.site G))
    (paths : 2*i.l ≤ i.t) (err : i.e ≤ i.w) :
    i.site (trim G xs f g) = i.site G := by
  by_cases zero : F = 0
  · have empty : (i.site G).z ⊆ range 1 := by
      intro v hv
      have up : v ≤ 2*i.t+i.e := hr.upperZ _ hv
      exact mem_range.mpr (by omega)
    have h := (subperm_of_subset hr.clean empty).length_le
    rw [hr.sizeZ,length_range] at h
    change 2*i.b ≤ 1 at h
    simp [Cutoff.site,show i.b = 0 by omega,show i.l = 0 by omega]
  have hx : (trim G xs f g).x.take (i.b+i.l) = G.x.take (i.b+i.l) := by
    apply keep_take hr.sizeX
    intro v hv h
    have up : v ≤ i.t+i.l+i.e := hr.upperX _ hv
    obtain ⟨x,hit,rfl⟩ := mem_map.mp h
    have := r.markBand x hit
    omega
  have hy : (trim G xs f g).y.take i.b = G.y.take i.b := by
    apply keep_take hr.sizeY
    intro v hv h
    have up : v ≤ i.t+i.e := hr.upperY _ hv
    obtain ⟨x,hit,rfl⟩ := mem_map.mp h
    have := r.yBand x hit
    omega
  have hz : (trim G xs f g).sums.take (2*i.b) = G.sums.take (2*i.b) := by
    apply keep_take hr.sizeZ
    intro v hv h
    have up : v ≤ 2*i.t+i.e := hr.upperZ _ hv
    rcases mem_append.mp h with h | h <;> obtain ⟨x,hit,rfl⟩ := mem_map.mp h <;>
      have := r.yBand x hit <;> omega
  simp only [Cutoff.site,hx,hy,hz]

structure Adjusted (G : Goal) (j : Cutoff) (m : ℕ) : Prop where
  x : G.x.length = j.b+j.l
  y : G.y.length = j.b
  sums : G.sums.length = 2*j.b
  marks : G.marks.length+m = 2*j.l
  sub : G.marks ⊆ G.x
  band : Block (j.t-j.l) j.e G.marks
  cover : ∀ v ∈ G.x, j.t ≤ v+j.l → v ∈ G.marks
  ranks : Prefix (j.site G)

theorem marks_sub (h : j.Finish G) : G.marks ⊆ G.x :=
  fun _ hv => mem_of_mem_drop (h.marks.symm.subset hv)

/-- This argument only needs the original end and the strict upper
bound on X positions. The latter absorbs the loss of mark count. -/
theorem Reserved.adjusted (r : Reserved G F k xs f g) (hg : G.simple)
    (sorted : Sorted G) (h : j.Finish G) (room : ∀ v ∈ G.x, v < j.t+j.l)
    (few : 8*xs.length ≤ j.e) :
    Adjusted (trim G xs f g) (adjust j xs.length) xs.length := by
  have orig := h.last hg sorted
  have part := r.perms hg (marks_sub h)
  let A := trim G xs f g
  let a := adjust j xs.length
  have hx : A.x.length = a.b+a.l := by
    have ex := part.x.length_eq
    have ey := part.y.length_eq
    rw [length_append,length_map,h.x] at ex
    rw [length_append,length_map,h.y] at ey
    change A.x.length+xs.length = j.b+j.l at ex
    change A.x.length = j.b-xs.length+j.l
    omega
  have hy : A.y.length = a.b := by
    have ey := part.y.length_eq
    rw [length_append,length_map,h.y] at ey
    change A.y.length+xs.length = j.b at ey
    change A.y.length = j.b-xs.length
    omega
  have hz : A.sums.length = 2*a.b := by
    have ez := part.sums.length_eq
    rw [length_append,length_append,length_map,length_map,h.z] at ez
    change A.sums.length+(xs.length+xs.length) = 2*j.b at ez
    change A.sums.length = 2*(j.b-xs.length)
    omega
  have hm : A.marks.length+xs.length = 2*j.l := by
    have em := part.marks.length_eq
    rw [length_append,length_map,← orig.marks.length_eq,orig.ends.size] at em
    exact em
  have sub : A.marks ⊆ A.x := by
    intro v hv
    exact mem_filter.mpr ⟨marks_sub h (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  have clean : A.simple := trim_simple hg
  refine ⟨hx,hy,hz,hm,sub,?_,?_,?_⟩
  · intro v hv
    have via : v ∈ G.marks := (mem_filter.mp hv).1
    have lo : j.t-j.l ≤ v+j.e := (orig.ends.band v (orig.marks.symm.subset via)).1
    have hi := room v (marks_sub h via)
    change j.t-j.l ≤ v+j.e ∧ v < j.t-j.l+A.marks.length+j.e
    omega
  · intro v hv late
    have inX : v ∈ G.x := (mem_filter.mp hv).1
    have hit := orig.ends.cover v (orig.x.symm.subset inX) late
    exact mem_filter.mpr ⟨orig.marks.subset hit,(mem_filter.mp hv).2⟩
  · change Prefix (a.site A)
    refine ⟨?_,?_,?_,clean.1.take,clean.2.1.take,clean.2.2.1.take,?_,?_,?_⟩
    · simp [Cutoff.site,hx]
    · simp [Cutoff.site,hy]
    · simp [Cutoff.site,hz]
    · intro v hv
      exact orig.ranks.upperX v (orig.x.symm.subset (mem_filter.mp (mem_of_mem_take hv)).1)
    · intro v hv
      exact orig.ranks.upperY v (orig.y.symm.subset (mem_filter.mp (mem_of_mem_take hv)).1)
    · intro v hv
      exact orig.ranks.upperZ v (orig.z.symm.subset (mem_filter.mp (mem_of_mem_take hv)).1)

variable {U V p B D N d l z sep n s : ℕ} {Δ : ℤ} {px py pm : List ℕ} {es : List Edge}

local notation "goal₀" => free U V p k px py pm es
local notation "last₀" => stop U px F (height (measured px py es) F) n z

theorem profile_finish
    (pr : Schedule.Profile U V p k B D N d l F z sep n Δ s px py pm es) :
    (last₀).Finish goal₀ :=
  pr.top.finish pr.placed.partition free_sorted (pr.data.final.localBounds pr.placed.partition)

theorem removed_of_profile
    (pr : Schedule.Profile U V p k B D N d l F z sep n Δ s px py pm es)
    (r : Reserved goal₀ F z xs f g) : Removed goal₀ xs f g :=
  r.perms (simple pr.placed.partition) (marks_sub (profile_finish pr))

theorem end_of_profile
    (pr : Schedule.Profile U V p k B D N d l F z sep n Δ s px py pm es)
    (r : Reserved goal₀ F z xs f g) (few : 8*xs.length ≤ (last₀).e) :
    Adjusted (trim goal₀ xs f g) (adjust last₀ xs.length) xs.length := by
  refine r.adjusted (simple pr.placed.partition) free_sorted (profile_finish pr) ?_ few
  intro v hv
  have hv' := mem_range.mp (pr.placed.partition.xRanks.subset (mem_append_left _ hv))
  rw [pr.top.sizes] at hv'
  exact hv'

#print axioms Reserved.site_eq
#print axioms removed_of_profile
#print axioms end_of_profile

end Cut.Opening.Prepare.Rest
