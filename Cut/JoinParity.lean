import Cut.JoinMoment

/-!
The common parity of the two openings. Summing the coefficients on
their marked colors gives one contribution at each principal vertex
and subtracts the matching parent contribution for every skeleton edge
other than the cut connection.
-/

namespace Cut.Join.Grid

open Finset G57

variable {m q N : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height : Principal m → ℕ}

def marked (side color : Principal m → Bool) (x : Principal m) : ℕ :=
  if color x = side x then 1 else 0

def diff (side color : Principal m → Bool) (parent : Principal m → Principal m)
    (x : Principal m) := (marked side color x : ℤ) - marked side color (parent x)

theorem marked_sum (side color : Principal m → Bool) (parent : Principal m → Principal m) :
    imbalance side color parent false + imbalance side color parent true =
      ∑ x, coefficient parent x * (marked side color x : ℤ) := by
  let f := fun x => coefficient parent x * (marked side color x : ℤ)
  have he (s) : imbalance side color parent s = ∑ x ∈ half side s, f x := by
    rw [imbalance,sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    simp [f,marked,(mem_filter.mp hx).2]
  rw [he,he,half,half]
  have h : univ.filter (fun x => side x = true) = univ.filter (fun x => ¬side x = false) := by
    ext x; simp
  rw [h,sum_filter_add_sum_filter_not]

theorem marked_total (side color : Principal m → Bool) (parent : Principal m → Principal m) :
    imbalance side color parent false + imbalance side color parent true =
      (∑ x, (marked side color x : ℤ)) -
      ∑ y ∈ descend parent univ, (marked side color (parent y) : ℤ) := by
  rw [marked_sum,← sum_fiberwise (descend parent univ) parent
    (fun y => (marked side color (parent y) : ℤ)),← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have e := Finset.sum_congr (s₁ := (descend parent univ).filter (fun y => parent y = x))
    rfl (g := fun _ => (marked side color x : ℤ)) (f := fun y => (marked side color (parent y) : ℤ))
    (fun _ hy => by dsimp only; rw [(mem_filter.mp hy).2])
  rw [e,sum_const,nsmul_eq_mul,coefficient]
  ring

variable (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut)

include hr in
theorem nonroots : descend parent univ = univ \ ({some cut,p cut} : Finset (Principal m)) := by
  ext x
  simp [descend,hr.roots]

include hr hd in
theorem marked_split :
    imbalance side color parent false + imbalance side color parent true =
      (marked side color (some cut) : ℤ) + marked side color (p cut) +
        ∑ y ∈ descend parent univ, diff side color parent y := by
  have hn : some cut ≠ p cut := fun e => hd.separated (congrArg side e)
  rw [marked_total,nonroots hr]
  have total := sum_sdiff (subset_univ ({some cut,p cut} : Finset (Principal m)))
    (f := fun x => (marked side color x : ℤ))
  rw [sum_pair hn] at total
  rw [← total]
  simp only [diff,sum_sub_distrib]
  omega

def child (p : SkeletonShape m) (parent : Principal m → Principal m) (i : Fin m) :=
  if parent (some i) = p i then some i else p i

include hr in
theorem orientation (i) (hi : i ≠ cut) :
    (child p parent i = some i ∧ parent (child p parent i) = p i) ∨
    (child p parent i = p i ∧ parent (child p parent i) = some i) := by
  unfold child
  split
  · exact Or.inl ⟨rfl,by assumption⟩
  · exact Or.inr ⟨rfl,(hr.edge i hi).2.resolve_left (by assumption)⟩

include hr hd in
theorem children_image (root : p.Rooted) :
    ((univ.erase cut).image (child p parent)) = descend parent univ ∧
    Set.InjOn (child p parent) (↑(univ.erase cut)) := by
  have inj : Set.InjOn (child p parent) (↑(univ.erase cut)) := by
    obtain ⟨d,h⟩ := root
    intro i hi j hj e
    have ep := congrArg parent e
    rcases orientation hr i (mem_erase.mp hi).1 with ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases orientation hr j (mem_erase.mp hj).1 with ⟨c,d'⟩ | ⟨c,d'⟩ <;>
        rw [a,c] at e <;> rw [b,d'] at ep
    · exact Option.some.inj e
    · exact (lt_asymm (h i j ep) (h j i e.symm)).elim
    · exact (lt_asymm (h i j e) (h j i ep.symm)).elim
    · exact Option.some.inj ep
  refine ⟨eq_of_subset_of_card_le ?_ ?_,inj⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi := (mem_erase.mp hi).1
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases orientation hr i hi with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [b,a]
    · exact (hr.edge i hi).1.symm
    · exact (hr.edge i hi).1
  · have hn : some cut ≠ p cut := fun e => hd.separated (congrArg side e)
    rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),nonroots hr,
      card_sdiff_of_subset (subset_univ _),card_pair hn,card_univ,card_univ,
      Fintype.card_option,Fintype.card_fin]
    omega

#print axioms marked_split
#print axioms children_image

private theorem same_parity (a b s : Bool) :
    (((if a = s then 1 else 0 : ℕ) : ℤ) - (if b = s then 1 else 0 : ℕ)) % 2 =
      ((a.toNat : ℤ) + b.toNat) % 2 := by
  cases a <;> cases b <;> cases s <;> decide

private theorem opposite_parity (a b s t : Bool) (hne : s ≠ t) :
    (((if a = s then 1 else 0 : ℕ) : ℤ) + (if b = t then 1 else 0 : ℕ)) % 2 =
      ((a.toNat : ℤ) + b.toNat + 1) % 2 := by
  cases a <;> cases b <;> cases s <;> cases t <;> first | contradiction | decide

include hr hd in
theorem child_parity {i : Fin m} (hi : i ≠ cut) :
    diff side color parent (child p parent i) % 2 = (L.len i : ℤ) % 2 := by
  have hp := hd.parity i
  rw [diff,marked,marked,hr.same,same_parity]
  rcases orientation hr i hi with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [b,a] <;> omega

include hr hd in
theorem opening_parity (root : p.Rooted) (order : L.order = N+1) :
    (imbalance side color parent false + imbalance side color parent true) % 2 =
      ((N:ℤ)+1) % 2 := by
  obtain ⟨img,inj⟩ := children_image hr hd root
  have he : (∑ i ∈ univ.erase cut, diff side color parent (child p parent i)) % 2 =
      (∑ i ∈ univ.erase cut, (L.len i : ℤ)) % 2 := by
    rw [sum_int_mod,sum_int_mod (univ.erase cut) 2 (fun i => (L.len i : ℤ))]
    apply congrArg (· % 2)
    apply Finset.sum_congr rfl
    intro i hi
    exact child_parity hr hd (mem_erase.mp hi).1
  have hl : ∑ i, L.len i = N := Nat.add_right_cancel order
  rw [← add_sum_erase _ _ (mem_univ cut)] at hl
  have hp := opposite_parity (color (some cut)) (color (p cut)) _ _ hd.separated
  have hc := hd.parity cut
  rw [marked_split hr hd,← img,sum_image inj,marked,marked]
  rw [← Nat.cast_sum] at he
  omega

/-- Varying one order by twice an offset in the available range gives
the required divisibility without changing the parity. -/
theorem adjust_order {p n₁ n₂ : ℕ} (hp : 0 < p) (le : n₁+n₂ ≤ N+1)
    (parity : (n₁+n₂) % 2 = (N+1) % 2) :
    ∃ v t, v < p ∧ n₁ + 2*v + n₂ + 2*p*t = N+1 := by
  let d := (N+1-n₁-n₂)/2
  have h : n₁+n₂+2*d = N+1 := by unfold d; omega
  refine ⟨d % p,d / p,Nat.mod_lt _ hp,?_⟩
  have := Nat.mod_add_div d p
  rw [Nat.mul_assoc 2 p]
  omega

#print axioms opening_parity
#print axioms adjust_order

end Cut.Join.Grid
