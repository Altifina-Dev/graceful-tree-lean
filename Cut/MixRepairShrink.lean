import Cut.MixRepairOpen

/-!
Large displacements contract twice at an opening, first in the new
row and then in each selected row. Above the central range this
decreases 25 times the magnitude by at least K. Thus an integer
depth bound follows directly from a bound on M/K.
-/

namespace Cut.MixRepair
open Rotation List

def Shrink (K x y : ℤ) := |y| ≤ K ∨ 25*|y| ≤ 24*|x|
def Reach (K : ℤ) (d : ℕ) (x : ℤ) := 25*|x| ≤ 25*K+(d:ℤ)*K

def Suitable (path : Bool) (K : ℤ) (legal : Port → Prop) (z : Port) (f : Pot) :=
  z ∈ ports path f ∧ ∀ u ∈ rest path z f, legal u ∧ Shrink K z.2 u.2

def Ordinary (path : Bool) (K : ℤ) (legal : Port → Prop) (owner : Port → Pot)
    (pool : List Port) := ∀ z ∈ pool, Suitable path K legal z (owner z)

/-- The choices may avoid any list of up to n previously opened rows.
Each item on the list is its row's unique designation. -/
def Choices (path : Bool) (K : ℤ) (legal : Port → Prop) (pool : List Port) (n : ℕ) :=
  ∀ z, legal z → ¬ Within K z.2 → ∀ banned : List Port, banned.length ≤ n →
    ∃ f, Suitable path K legal z f ∧ rest path z f ⊆ pool ∧ (rest path z f).Disjoint banned

def cost (d : ℕ) := 5*26^d

variable {path : Bool} {K x y z : ℤ} {d n m : ℕ} {legal : Port → Prop}
  {owner : Port → Pot} {pool lost left : List Port}

theorem Shrink.trans (a : Shrink K x y) (b : Shrink K y z) : Shrink K x z := by
  unfold Shrink at *
  have := abs_nonneg y
  omega

theorem Reach.zero (r : Reach K 0 x) : Within K x := by
  simp only [Reach,Nat.cast_zero,zero_mul,abs_eq_max_neg] at r
  unfold Within
  omega

theorem Reach.next (hk : 0 ≤ K) (r : Reach K (d+1) x)
    (near : Shrink K x y) : Reach K d y := by
  have pos := mul_nonneg (Int.natCast_nonneg d) hk
  unfold Shrink at near
  unfold Reach at *
  rw [Nat.cast_succ,add_mul,one_mul] at r
  simp only [abs_eq_max_neg] at near r ⊢
  omega

theorem cost_pos (d : ℕ) : 5 ≤ cost d := by
  have : 0 < (26:ℕ)^d := pow_pos (by decide) _
  unfold cost
  omega

theorem cost_step (d : ℕ) : cost (d+1) = 26*cost d := by
  unfold cost
  rw [pow_succ]
  ring

theorem Ordinary.own (o : Ordinary path K legal owner pool) : Own path owner pool :=
  fun z hz => (o z hz).1

theorem Ordinary.sub (o : Ordinary path K legal owner pool) (h : left ⊆ pool) :
    Ordinary path K legal owner left := fun _ hz => o _ (h hz)

theorem Ordinary.remaining (o : Ordinary path K legal owner pool) (p : pool.Perm (lost ++ left)) :
    Ordinary path K legal owner left := o.sub fun _ hz => p.symm.subset (mem_append_right _ hz)

theorem Choices.after (h : Choices path K legal pool n) (p : pool.Perm (lost ++ left))
    (le : lost.length+m ≤ n) : Choices path K legal left m := by
  intro z good far banned small
  obtain ⟨f,s,sub,dis⟩ := h z good far (lost ++ banned) (by rw [length_append]; omega)
  refine ⟨f,s,?_,fun _ hu hb => dis hu (mem_append_right _ hb)⟩
  intro u hu
  exact (mem_append.mp (p.subset (sub hu))).resolve_left (fun hl => dis hu (mem_append_left _ hl))

theorem Choices.weaken (h : Choices path K legal pool n) (le : m ≤ n) :
    Choices path K legal pool m := fun z good far ban b => h z good far ban (b.trans le)

theorem first_open (hk : 0 ≤ K) (o : Ordinary path K legal owner pool)
    (h : Choices path K legal pool n) {u : Port}
    (good : legal u) (r : Reach K (d+1) u.2) (far : ¬ Within K u.2) :
    ∃ (f : Pot) (tickets children left : List Port),
      pool.Perm (tickets ++ left) ∧ tickets.length ≤ 5 ∧ children.length ≤ 25 ∧
      (u :: contents path (tickets.map owner)).Perm (ports path f ++ children) ∧
      ∀ v ∈ children, legal v ∧ Reach K d v.2 := by
  obtain ⟨f,s,sub,_⟩ := h u good far [] (Nat.zero_le _)
  let tickets := rest path u f
  obtain ⟨left,p⟩ := take_tickets (rest_unique _ _ _) sub
  have own := o.own.sub sub
  have size := rest_size s.1
  refine ⟨f,tickets,exposed path owner tickets,left,p,size,
    own.size.trans (by omega),?_,?_⟩
  · refine (own.split.cons _).trans ?_
    rw [← cons_append]
    exact (perm_cons_erase s.1).symm.append_right _
  · intro v hv
    obtain ⟨b,hb,m⟩ := mem_flatMap.mp hv
    obtain ⟨ok,step⟩ := (o b (sub hb)).2 v m
    exact ⟨ok,r.next hk (((s.2 b hb).2).trans step)⟩

#print axioms first_open

end Cut.MixRepair
