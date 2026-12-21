import Cut.JoinRunRanks

/-!
Run placement before the anchors. Runs that join two principal vertices
use successive subintervals of the first window. Each remaining run
takes a single step in each window before proceeding to an anchor.
-/

namespace Cut.Join.Grid.Run

open Finset

variable {ι : Type*} {A : Finset ι} {f : ι → Run} {q : ι → ℕ}
    {P d L Q T R g : ℕ} {used : Bool → List ℕ}

def win (f : ι → Run) (x : ι × ℕ) := if (f x.1).joined then 0 else x.2-1
def part (f : ι → Run) (x : ι × ℕ) := if (f x.1).joined then x.2-1 else 0

def time (f : ι → Run) (q : ι → ℕ) (Q : ℕ) (x : ι × ℕ) :=
  (2*Q+2)*q x.1 + (f x.1).stage 1 x.2

def early (A : Finset ι) (f : ι → Run) (used : Bool → List ℕ) (q : ι → ℕ) (P L Q g : ℕ) :
    Sites (ι × ℕ) :=
  let lo := fun x : ι × ℕ => windowStart P L Q (q x.1) (win f x) (part f x)
  ⟨jobs A f,time f q Q,prev f,old f,used,lo,fun x => lo x + stride L Q (q x.1),g⟩

structure Early (A : Finset ι) (f : ι → Run) (used : Bool → List ℕ) (q : ι → ℕ)
    (P T R d L Q g : ℕ) : Prop where
  starts : Starts A f used T R g
  large : Sites.needed L Q g ≤ d
  pos : 0 < d
  gap : g ≤ d
  unit : 0 < L
  small : ∀ i ∈ A, d ≤ q i
  width : ∀ i ∈ A, (f i).n ≤ Q
  last : ∀ i ∈ A, (f i).joined = false → (f i).n ≤ L*L+1
  left : ∀ i ∈ A, (f i).a ≤ P+q i
  right : ∀ i ∈ A, (f i).joined = true → (f i).b ≤ P+q i
  capacity : ∀ a, (A.filter (fun i => q i/d = a)).card ≤ 2
  ordered : ∀ b, (used b).Pairwise (separated d)
  least : ∀ b, ∀ t ∈ used b, (if b then 2*P else P) ≤ t

namespace Early

variable (h : Early A f used q P T R d L Q g)
include h

theorem count (a : ℕ) : ((jobs A f).filter (fun x => q x.1/d = a)).card ≤ 2*Q := by
  have sub : (jobs A f).filter (fun x => q x.1/d = a) ⊆
      (A.filter (fun i => q i/d = a)) ×ˢ Icc 1 Q := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hi,hl,hu⟩ := mem_jobs.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,he⟩,mem_Icc.mpr ⟨hl,hu.trans (h.width _ hi)⟩⟩
  have := card_le_card sub
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at this
  exact this.trans (Nat.mul_le_mul_right _ (h.capacity a))

theorem order {x y : ι × ℕ} (hx : x ∈ jobs A f) (le : time f q Q y ≤ time f q Q x) :
    q y.1 ≤ q x.1 := by
  obtain ⟨hi,_,hu⟩ := mem_jobs.mp hx
  have lim := hu.trans (h.width _ hi)
  have st : (f x.1).stage 1 x.2 < 2*Q+2 := by
    simp only [stage,band,Nat.mul_one]
    split_ifs <;> omega
  by_contra hn
  have lt := Nat.mul_le_mul_left (2*Q+2) (Nat.lt_of_not_ge hn)
  rw [Nat.mul_succ] at lt
  unfold time at le
  omega

theorem schedule : Sites.Schedule (early A f used q P L Q g) := by
  constructor
  · exact fun x _ => prev_size _ x
  · intro x hx y hy hm
    have := (step (K := 1) (by decide) hx hy hm).1
    change time f q Q y < time f q Q x
    have eq : y.1 = x.1 := by
      rcases mem_prev.mp hy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
    unfold time
    rw [eq] at this ⊢
    omega
  · exact fun _ hx _ hy hm => (h.starts.at_start (K := 1) (by decide) hx hy hm).2.1
  · exact fun _ hx _ hy _ hz h₁ h₂ ne => h.starts.distinct hx hy hz h₁ h₂ ne

theorem windows : Sites.Windows (early A f used q P L Q g) (fun x => q x.1)
    (win f) (part f) P d L Q := by
  refine ⟨h.schedule,fun _ _ => rfl,fun _ _ => rfl,fun _ hx _ _ le => h.order hx le,
    ?_,h.large,h.pos,h.gap,h.unit,fun _ hx => h.small _ (mem_jobs.mp hx).1,?_,?_,
    h.count,h.ordered,h.least⟩
  · intro x hx y hy hm
    have hi := (mem_jobs.mp hx).1
    rcases (starting (K := 1) (by decide) hx hy hm).2 with rfl | ⟨hj,rfl⟩
    · exact h.left _ hi
    · simpa [early,old] using h.right _ hi hj
  · intro x hx
    obtain ⟨hi,hl,hu⟩ := mem_jobs.mp hx
    have := h.width _ hi
    unfold part
    split <;> omega
  · intro x hx
    obtain ⟨hi,_,hu⟩ := mem_jobs.mp hx
    unfold win
    split
    · omega
    · rename_i e
      have := h.last _ hi (by simpa using e)
      omega

theorem assign : ∃ r, Positioned A f used g r ∧
    (∀ x ∈ jobs A f, P ≤ r x ∧ inWindow L (q x.1) (win f x) (r x-P)) ∧
    ∀ i ∈ A, (f i).joined = true → ∀ t, 1 ≤ t → t < (f i).n → r (i,t) < r (i,t+1) := by
  obtain ⟨r,hr⟩ := h.windows.assign
  have c : Covers A f (early A f used q P L Q g) :=
    fun i hi _ ht => cover hi (h.starts.positive i hi) ht
  refine ⟨r,positioned hr rfl rfl c,fun x hx => h.windows.location hx (hr.window x hx),?_⟩
  intro i hi hj t pos ht
  have a := (hr.window (i,t) (mem_jobs.mpr ⟨hi,pos,ht.le⟩)).2
  have b := (hr.window (i,t+1) (mem_jobs.mpr ⟨hi,by dsimp [inside]; omega⟩)).1
  simp only [early,win,part,hj,if_true,windowStart,Nat.add_sub_cancel] at a b
  rw [Nat.add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel pos] at a
  exact a.trans_le b

#print axioms assign

end Early

end Cut.Join.Grid.Run
