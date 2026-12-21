import Cut.BalanceDepthAssign
import Cut.BalanceDepthSpread

/-!
Choose an even depth just above each center. A bin has width 4w
in half-units. The perturbation of a site is less than w/10 and
the perturbation of every associated entry is less than w/5.
-/

namespace Cut.BalanceDepth
open ScaleHigh Boundary

structure Params (S : ℤ) (L h j w μ W : ℕ) : Prop where
  large : Large S
  width : W = 2*j*w
  pos : 0 < j
  even : w % 2 = 0
  boundary : 20*R S < w
  room : 20*losses L h < w
  wide : μ ≤ w
  many : 10000*h ≤ j*μ
  rounding : 10000*roundoff L j ≤ μ
  late : 20 ≤ μ

variable {V : Type*} {C : Type*} {f : Frame V C} {S : ℤ} {L h j w μ W : ℕ}

namespace Frame

def target (f : Frame V C) (b : C → Fin j) (w : ℕ) (x : V) :=
  center w (some (f.side x)) (b (f.block x))

def Close (f : Frame V C) (b : C → Fin j) (w : ℕ) (t : V → ℤ) :=
  ∀ x, 10 * |t x - f.target b w x| < w

variable [Fintype V] [DecidableEq C]

private theorem perturb (u : f.Good S L) (p : Params S L h j w μ W)
    {t : V → ℤ} {b : C → Fin j} (q : f.Close b w t) (r : Row V) (m : r ∈ f.rows) :
    5 * |(r.entry t).depth - center w (f.phase r) (b (f.owner r))| < w := by
  have far := p.boundary
  have pos := p.room
  rcases mem_rows.mp m with a | ⟨x,y,a,rfl⟩
  · have near := q r.first
    obtain ⟨x,i,g,d,e⟩ : ∃ x i g d, r = Row.single x i g d ∧ |d| ≤ 2*R S := by
      rcases mem_singles.mp a with e | ⟨v,hv,e⟩ | ⟨v,hv,e⟩
      · have := p.large.room
        exact ⟨_,_,_,0,e,by rw [abs_zero]; omega⟩
      · have j := (u.known _ _ hv).2
        unfold Row.closed at e
        refine ⟨_,_,_,_,e,?_⟩
        split <;> simpa using j
      · have j := (u.valid _ _ hv).bound p.large
        cases v <;> simp only [Row.mate,Task.depth] at e j <;>
          exact ⟨_,_,_,_,e,by simpa using j⟩
    obtain ⟨rfl,bound⟩ := e
    simp only [Row.entry,phase,owner,Row.first,target,abs_eq_max_neg] at near bound ⊢
    omega
  · obtain ⟨c,i,k⟩ := u.inside _ _ a
    have ax := q x
    have ay := q y
    simp only [target,i,k,← c] at ax ay
    simp only [Row.entry,phase,owner,Row.first,← center_internal]
    simp only [abs_eq_max_neg] at ax ay ⊢
    omega

variable [DecidableEq V]

private theorem choose (u : f.Good S L) (c : f.Counts h)
    (p : Params S L h j w μ W) (b : C → Fin j) :
    ∃ t, f.Close b w t ∧ (∀ x, t x % 2 = 0) ∧ ∀ l, (f.used t l).Nodup := by
  let z (x : V) (n : ℕ) := f.target b w x + 2*n
  let options (x : V) := (Finset.range (losses L h+1)).image (z x)
  have size (x : V) : losses L h < (options x).card := by
    have inj : Function.Injective (z x) := by
      intro i k eq
      unfold z at eq
      omega
    unfold options
    rw [Finset.card_image_of_injective _ inj,Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨t,m,nd⟩ := u.assign c options size
  refine ⟨t,?_,?_,nd⟩
  · intro x
    obtain ⟨n,hn,e⟩ := Finset.mem_image.mp (m x)
    have := Finset.mem_range.mp hn
    have := p.room
    rw [← e,abs_eq_max_neg]
    unfold z
    omega
  · intro x
    obtain ⟨n,_,e⟩ := Finset.mem_image.mp (m x)
    have even : f.target b w x % 2 = 0 := center_even p.even _ _
    unfold z at e
    omega

structure Layout (f : Frame V C) (S : ℤ) (L w W : ℕ) (b : C → Fin j) (t : V → ℤ) : Prop where
  even : ∀ x, t x % 2 = 0
  above : ∀ x, 4*R S < t x
  fresh : ∀ l, (f.used t l).Nodup
  interior : ∀ r ∈ f.rows, 2*R S < (r.entry t).depth ∧ (r.entry t).depth < 2*W
  located : ∀ r ∈ f.rows, 4*(w : ℤ)*(f.bucket b r).val < (r.entry t).depth ∧
    (r.entry t).depth < 4*(w : ℤ)*((f.bucket b r).val+1 : ℤ)
  spread : ∀ (l : Lane) (i : Fin j),
    j * ((f.demands l).toFinset.filter (fun r => f.bucket b r = i)).card ≤
      (f.demands l).length + roundoff L j

theorem Good.place (u : f.Good S L) (c : f.Counts h)
    (p : Params S L h j w μ W) :
    ∃ (b : C → Fin j) (t : V → ℤ), f.Layout S L w W b t := by
  obtain ⟨b,spread⟩ := u.distribute p.pos
  obtain ⟨t,near,even,fresh⟩ := choose u c p b
  have far := p.boundary
  have pos := p.room
  have bins (r : Row V) (m : r ∈ f.rows) :=
    in_bin (w := w) (k := f.phase r) (i := b (f.owner r)) (t := (r.entry t).depth)
      (by have := perturb u p near r m; omega)
  refine ⟨b,t,even,?_,fresh,?_,bins,spread⟩
  · intro x
    have := near x
    have le : (w : ℤ) ≤ f.target b w x := center_low _ _
    rw [abs_eq_max_neg] at this
    omega
  · intro r m
    have e := perturb u p near r m
    have le := center_low (w := w) (f.phase r) (b (f.owner r))
    rw [abs_eq_max_neg] at e
    refine ⟨by omega,lt_of_lt_of_le (bins r m).2 ?_⟩
    rw [p.width]
    push_cast
    have top := (bin (f.phase r) (b (f.owner r))).isLt
    have cmp : ((bin (f.phase r) (b (f.owner r))).val+1 : ℤ) ≤ j := by omega
    apply (mul_le_mul_of_nonneg_left cmp (by omega : 0 ≤ 4*(w : ℤ))).trans
    exact le_of_eq (by ring)

#print axioms Good.place

end Frame
end Cut.BalanceDepth
