import Cut.MixRepairFlip

/-!
Sign choices use only one-dimensional families. An error is split
into pieces of magnitude at most M/100. For each nonzero piece v
the two requested values r and v−r are separated, with opposite
signs and distinct magnitudes.
-/

namespace Cut.MixRepair
open Rotation List

def Trial (M r : ℤ) := 2*M ≤ 100*r ∧ 100*r ≤ 3*M

def Pairs (path : Bool) (M : ℤ) (pool : List Port) (n : ℕ) :=
  ∀ e ∈ lengths path, ∀ v, v ≠ 0 → 100*|v| ≤ M → ∀ banned : List Port, banned.length ≤ n →
    ∃ r, Trial M r ∧ Signed M e r ∈ pool ∧ Signed M e (v-r) ∈ pool ∧
      Signed M e r ∉ banned ∧ Signed M e (v-r) ∉ banned

def OddChoice (path : Bool) (M : ℤ) (pool : List Port) :=
  path = true → ∀ e ∈ lengths path,
    ∃ r, Trial M r ∧ r%2 ≠ gap M%2 ∧ Signed M e r ∈ pool

variable {path : Bool} {K M r w v : ℤ} {owner : Port → Pot} {pool lost left : List Port}
  {e : Edge} {n m k : ℕ}

theorem Trial.short (a : Trial M r) (h : 10000 ≤ M) : Short M r := by
  unfold Trial at a
  unfold Short
  rw [abs_eq_max_neg]
  omega

theorem Trial.partner (a : Trial M r) (h : 10000 ≤ M) (small : 100*|v| ≤ M)
    (ne : v ≠ 0) : Short M (v-r) ∧ r ≠ v-r ∧ |r| ≠ |v-r| := by
  unfold Trial at a
  unfold Short
  simp only [abs_eq_max_neg] at small ⊢
  omega

theorem Pairs.after (h : Pairs path M pool n) (p : pool.Perm (lost ++ left))
    (le : lost.length+m ≤ n) : Pairs path M left m := by
  intro e he v nz small banned b
  obtain ⟨r,a,i,j,u,t⟩ := h e he v nz small (lost ++ banned) (by rw [length_append]; omega)
  exact ⟨r,a,(mem_append.mp (p.subset i)).resolve_left (fun hl => u (mem_append_left _ hl)),
    (mem_append.mp (p.subset j)).resolve_left (fun hl => t (mem_append_left _ hl)),
    fun hb => u (mem_append_right _ hb),fun hb => t (mem_append_right _ hb)⟩

theorem Pairs.weaken (h : Pairs path M pool n) (le : m ≤ n) : Pairs path M pool m :=
  fun e he v a b ban c => h e he v a b ban (c.trans le)

theorem flip_pair (h : 10000 ≤ M) (o : Ordinary path K (Good path M) owner pool)
    (pairs : Pairs path M pool n) (he : e ∈ lengths path)
    (nz : v ≠ 0) (small : 100*|v| ≤ M) :
    ∃ taken left js, pool.Perm (taken ++ left) ∧ taken.length = 2 ∧
      Added path M owner taken js ∧
      ∀ d ∈ lengths path, err path js d = delta e (-2*v) d := by
  obtain ⟨r,a,i,j,_⟩ := pairs e he v nz small [] (Nat.zero_le _)
  obtain ⟨b,ne,_⟩ := a.partner h small nz
  obtain ⟨x,g,u⟩ := flip_one h o he (a.short h) i
  obtain ⟨y,k,t⟩ := flip_one h o he b j
  have clean : [Signed M e r,Signed M e (v-r)].Nodup := by simp [Signed,ne]
  have sub : [Signed M e r,Signed M e (v-r)] ⊆ pool := by simp [i,j]
  obtain ⟨l,p⟩ := take_tickets clean sub
  refine ⟨_,l,_,p,rfl,g.append k,?_⟩
  intro d hd
  rw [err_append,u d hd,t d hd]
  unfold delta
  split <;> omega

private theorem next_piece (h : 10000 ≤ M) (nz : w ≠ 0)
    (le : |w| ≤ (↑(k+1 : ℕ) : ℤ)*(M/100)) :
    ∃ v, v ≠ 0 ∧ 100*|v| ≤ M ∧ |w-v| ≤ (k:ℤ)*(M/100) := by
  have pos := mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ M/100 by omega)
  rw [abs_eq_max_neg,Nat.cast_succ,add_mul,one_mul] at le
  refine ⟨max (-(M/100)) (min (M/100) w),?_⟩
  simp only [abs_eq_max_neg]
  omega

theorem err_empty (path : Bool) (e : Edge) : err path [] e = 0 := by
  have h := err_append path [] [] e
  rw [nil_append] at h
  omega

theorem flip_sum (h : 10000 ≤ M) (he : e ∈ lengths path)
    (o : Ordinary path K (Good path M) owner pool)
    (pairs : Pairs path M pool (2*k)) (le : |w| ≤ (k:ℤ)*(M/100)) :
    ∃ taken left js, pool.Perm (taken ++ left) ∧ taken.length ≤ 2*k ∧
      Added path M owner taken js ∧
      ∀ d ∈ lengths path, err path js d = delta e (-2*w) d := by
  induction k generalizing w pool with
  | zero =>
    have zero : w = 0 := by simp at le; exact le
    subst w
    refine ⟨[],pool,[],Perm.refl _,le_rfl,Added.empty ..,?_⟩
    intro d _
    unfold delta
    split <;> simp [err_empty]
  | succ k ih =>
    by_cases zero : w = 0
    · subst w
      refine ⟨[],pool,[],Perm.refl _,Nat.zero_le _,Added.empty ..,?_⟩
      intro d _
      unfold delta
      split <;> simp [err_empty]
    obtain ⟨v,nz,small,rest⟩ := next_piece h zero le
    obtain ⟨u,l,x,p,sz,a,eq⟩ := flip_pair h o pairs he nz small
    obtain ⟨b,z,y,q,size,good,done⟩ := ih (o.remaining p) (pairs.after p (by omega)) rest
    refine ⟨u ++ b,z,x ++ y,?_,?_,a.append good,?_⟩
    · rw [append_assoc]
      exact p.trans (q.append_left _)
    · rw [length_append]
      omega
    · intro d hd
      rw [err_append,eq d hd,done d hd]
      unfold delta
      split <;> omega

#print axioms flip_sum

end Cut.MixRepair
