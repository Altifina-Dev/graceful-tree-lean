import Cut.JoinPlace

/-!
Greedy placement in the common bands. Only the K+3 most recent
bands can interact with a new vertex or either of its incident sums.
We count all positions and sums from before the bands separately.
-/

namespace Cut.Join.Grid.Sites

open Finset

variable {α : Type*} {p : Sites α} {S : Finset α} {x : α} {r : α → ℕ}
    {j : α → ℕ} {T R K M : ℕ}

noncomputable def records (p : Sites α) (S : Finset α) (r : α → ℕ) :=
  S.toList.flatMap (fun x => (p.slots x).map (value r x))

theorem mem_records {u : Option α} (hx : x ∈ S) (hu : u ∈ p.slots x) :
    value r x u ∈ records p S r :=
  List.mem_flatMap.mpr ⟨x,mem_toList.mpr hx,List.mem_map_of_mem hu⟩

theorem records_count (s : Schedule p) (sub : S ⊆ p.work) :
    (records p S r).length ≤ 3*S.card := by
  have aux (xs : List α) (h : ∀ x ∈ xs, x ∈ p.work) :
      (xs.flatMap (fun x => (p.slots x).map (value r x))).length ≤ 3*xs.length := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
      obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,slots,
        List.length_cons,List.length_map]
      have := s.small _ hx
      have := ih hs
      omega
  have := aux S.toList (fun _ hx => sub (mem_toList.mp hx))
  rwa [length_toList] at this

structure Rows (p : Sites α) (j : α → ℕ) (T R K M : ℕ) : Prop where
  schedule : Schedule p
  lower : ∀ x ∈ p.work, p.lo x = T+j x*R
  upper : ∀ x ∈ p.work, p.hi x = T+(j x+1)*R
  ordered : ∀ x ∈ p.work, ∀ y ∈ p.work, p.stage y ≤ p.stage x → j y ≤ j x
  step : ∀ x ∈ p.work, ∀ y ∈ p.prev x, y ∈ p.work → j x ≤ j y+K
  starts : ∀ x ∈ p.work, ∀ y ∈ p.prev x, y ∉ p.work → j x ≤ K ∧ p.base y < T+R
  capacity : ∀ i, (p.work.filter (fun x => j x = i)).card ≤ M
  space : 2*p.g*(3*((p.used false).length+(p.used true).length+3*((K+3)*M))) < R
  gap : p.g ≤ R

namespace Rows

variable (b : Rows p j T R K M)
include b

theorem count (sub : S ⊆ p.work) (i : ℕ) (le : ∀ y ∈ S, j y ≤ i) :
    (S.filter (fun y => i ≤ j y+K+2)).card ≤ (K+3)*M := by
  classical
  let I := Icc (i-(K+2)) i
  let part := fun a => p.work.filter (fun y => j y = a)
  have size : I.card ≤ K+3 := by rw [Nat.card_Icc]; omega
  have contained : S.filter (fun y => i ≤ j y+K+2) ⊆ I.biUnion part := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨j y,mem_Icc.mpr ⟨by omega,le y hy⟩,mem_filter.mpr ⟨sub hy,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card contained
    _ ≤ ∑ a ∈ I, (part a).card := card_biUnion_le
    _ ≤ I.card • M := sum_le_card_nsmul I _ M (fun a _ => b.capacity a)
    _ ≤ _ := Nat.mul_le_mul_right M size

theorem ignore (hx : x ∈ p.work) (a : ℕ) (ha : p.inside x a)
    (u : Option α) (hu : u ∈ p.slots x) {y : α} (hy : y ∈ S) (sub : S ⊆ p.work)
    (h : p.Valid S r) (prev : ∀ y ∈ p.prev x, y ∈ p.work → y ∈ S)
    (closed : ∀ y ∈ S, ∀ z ∈ p.prev y, z ∈ p.work → z ∈ S)
    (v : Option α) (hv : v ∈ p.slots y) (e : u.isSome = v.isSome) (far : j y+K+2 < j x) :
    separated p.g (a + u.elim 0 r) (value r y v) := by
  have hy' := sub hy
  have hx' := ha.1
  have yr := (h.window y hy).2
  rw [b.lower x hx] at hx'
  rw [b.upper y hy'] at yr
  have h₁ := Nat.mul_le_mul_right R (show j y+2 ≤ j x by omega)
  rw [Nat.add_mul] at h₁
  rw [Nat.add_mul,Nat.one_mul] at yr
  have hg := b.gap
  right
  cases u <;> cases v <;> simp only [Option.isSome_none,Option.isSome_some,
    value,Option.elim_none,Option.elim_some,Bool.false_eq_true,Bool.true_eq_false] at e ⊢
  · omega
  · rename_i z w
    have hz := mem_some.mp hu
    have hw := mem_some.mp hv
    have hm : z ∈ p.work := by
      by_contra hn
      have := (b.starts x hx z hz hn).1
      omega
    have low := (h.window z (prev z hz hm)).1
    rw [b.lower z hm] at low
    have diff := b.step x hx z hz hm
    have ht := Nat.mul_le_mul_right R (show j y+1 ≤ j z by omega)
    rw [Nat.add_mul,Nat.one_mul] at ht
    have wt : r w < T+j y*R+R := by
      by_cases hw' : w ∈ p.work
      · have wr := (h.window w (closed y hy w hw hw')).2
        rw [b.upper w hw',Nat.add_mul,Nat.one_mul] at wr
        have := Nat.mul_le_mul_right R
          (b.ordered y hy' w hw' (b.schedule.earlier y hy' w hw hw').le)
        omega
      · rw [h.fixed w hw']
        have := (b.starts y hy' w hw hw').2
        omega
    omega

#print axioms count
#print axioms ignore

theorem supplied : Supplied p := by
  intro x hx S sub _ earlier prev closed r h
  let live := S.filter (fun y => j x ≤ j y+K+2)
  let bad := p.used false ++ p.used true ++ records p live r
  refine ⟨bad,?_,?_,?_⟩
  · have hl : live.card ≤ (K+3)*M := b.count sub _ (fun y hy =>
      b.ordered x hx y (sub hy) (earlier y hy))
    have hr := records_count (r := r) b.schedule (S := live)
      (Subset.trans (filter_subset _ _) sub)
    have sz : bad.length ≤ (p.used false).length+(p.used true).length+3*((K+3)*M) := by
      rw [List.length_append,List.length_append]
      omega
    have := (Nat.mul_le_mul_left (2*p.g) (Nat.mul_le_mul_left 3 sz)).trans_lt b.space
    rw [b.lower x hx,b.upper x hx,Nat.add_mul,Nat.one_mul]
    omega
  · intro a ha u hu z hz
    left
    apply List.mem_append_left
    cases u
    · exact List.mem_append_left _ hz
    · exact List.mem_append_right _ hz
  · intro a ha u hu y hy v hv e
    by_cases inside : j x ≤ j y+K+2
    · exact Or.inl (List.mem_append_right _ (mem_records (mem_filter.mpr ⟨hy,inside⟩) hv))
    · exact Or.inr (b.ignore hx a ha u hu hy sub h prev closed v hv e (by omega))

theorem assign : ∃ r, Valid p p.work r := place b.schedule b.supplied

#print axioms supplied
#print axioms assign

end Rows

end Cut.Join.Grid.Sites
