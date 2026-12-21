import Cut.MixRepairPairs

/-!
When two length errors are odd, select a row whose designated
length is in the third column and has parity opposite to the gap.
Swap the other two signed lengths. This changes their errors by
odd numbers while preserving all physical entries.
-/

namespace Cut.MixRepair
open Rotation List

def swapOthers (M : ℤ) (e : Edge) (f : Pot) (d : Edge) :=
  if d = e then signedValue M f d
  else gap M-signedValue M f e-signedValue M f d

def CorrectParity (path : Bool) (js : List Port) :=
  if path then (err path js first+err path js middle+err path js last)%2 = 0
  else err path js first%2 = 0

def EvenErrors (path : Bool) (js : List Port) :=
  ∀ e ∈ lengths path, err path js e%2 = 0

variable {path : Bool} {K M r : ℤ} {owner : Port → Pot} {pool js : List Port} {e : Edge}

theorem gap_sum (M : ℤ) (f : Pot) :
    signedValue M f first + signedValue M f middle + signedValue M f last = gap M := by
  simp [signedValue,signedCenter,first,middle,last,gap,Rotation.read,col]
  omega

theorem swap_perm (M : ℤ) (f : Pot) (he : e ∈ lengths true) :
    ((lengths true).map (swapOthers M e f)).Perm ((lengths true).map (signedValue M f)) := by
  have eq := gap_sum M f
  simp [lengths] at he
  have m : first ≠ middle := by decide
  have l : first ≠ last := by decide
  have n : middle ≠ last := by decide
  rcases he with rfl|rfl|rfl <;>
    simp only [lengths,map_cons,map_nil,swapOthers,m,m.symm,l,l.symm,n,n.symm,↓reduceIte]
  · rw [show gap M - signedValue M f first - signedValue M f middle = signedValue M f last by omega,
      show gap M - signedValue M f first - signedValue M f last = signedValue M f middle by omega]
    exact (Perm.swap ..).cons _
  · rw [show gap M - signedValue M f middle - signedValue M f first = signedValue M f last by omega,
      show gap M - signedValue M f middle - signedValue M f last = signedValue M f first by omega]
    exact reverse_perm [signedValue M f first,signedValue M f middle,signedValue M f last]
  · rw [show gap M - signedValue M f last - signedValue M f first = signedValue M f middle by omega,
      show gap M - signedValue M f last - signedValue M f middle = signedValue M f first by omega]
    exact Perm.swap ..

private theorem signed_safe (h : 10000 ≤ M) (small : 100*K ≤ M)
    (o : Ordinary true K (Good true M) owner pool)
    (a : Trial M r) (hit : Signed M e r ∈ pool) {d : Edge} (hd : d ∈ lengths true) :
    let x := signedValue M (owner (Signed M e r)) d
    x ≠ 0 ∧ x ≠ gap M ∧ 100*|x| ≤ 48*M := by
  dsimp only
  by_cases eq : d = e
  · subst d
    rw [signed_selected o hit]
    have := gap_bound h
    unfold Trial at a
    simp only [abs_eq_max_neg] at this ⊢
    omega
  have other := other_good o hit (mem_length hd) eq
  have keep := other.2.2.2 hd
  refine ⟨keep.1,keep.2 rfl,?_⟩
  have near := ((o _ hit).2 (d,read d (owner (Signed M e r)))
    (mem_rest.mpr ⟨mem_ports.mpr ⟨mem_length hd,rfl⟩,fun e => eq (congrArg Prod.fst e)⟩)).2
  have := center_bound h e
  unfold Trial at a
  simp only [signedValue,Shrink,Signed,abs_eq_max_neg] at near this ⊢
  have ce := center_bound h d
  rw [abs_eq_max_neg] at ce
  omega

theorem swap_one (h : 10000 ≤ M) (small : 100*K ≤ M)
    (o : Ordinary true K (Good true M) owner pool) (choice : OddChoice true M pool)
    (he : e ∈ lengths true) :
    ∃ taken left js, pool.Perm (taken ++ left) ∧ taken.length = 1 ∧
      Added true M owner taken js ∧
      ∀ d ∈ lengths true, err true js d%2 = if d = e then 0 else 1 := by
  obtain ⟨r,a,odd,hit⟩ := choice rfl e he
  let f := owner (Signed M e r)
  have pick : signedValue M f e = r := signed_selected o hit
  have perm := swap_perm M f he
  let g := swapOthers M e f
  have legal : ∀ z ∈ edited true M f g, Good true M z := by
    apply edit_good
    · exact fun _ hd no => other_good o hit hd (fun eq => no (eq.symm ▸ he))
    intro d hd
    obtain ⟨u,hu,eq⟩ := mem_map.mp (perm.subset (mem_map_of_mem hd))
    have valid := signed_safe h small o a hit hu
    change signedValue M (owner (Signed M e r)) u = g d at eq
    rw [← eq]
    exact Good.of_signed h hd valid.1 (fun _ => valid.2.1) valid.2.2
  have keep : ((edited true M f g).map (actual true M)).Perm
      ((ports true f).map (actual true M)) := by
    apply edit_assets
    simpa only [map_map,Function.comp_def] using perm.map (fun x => |x|)
  refine ⟨[Signed M e r],pool.erase (Signed M e r),_,perm_cons_erase hit,rfl,
    ⟨edit_counts true M f g,?_,legal,?_⟩,?_⟩
  · rw [edited,length_map]
    exact edges_le _
  · rw [map_cons,map_nil,contents,flatMap_cons,flatMap_nil,append_nil]
    exact keep
  · intro d hd
    rw [edit_error _ _ _ hd]
    unfold g swapOthers
    split
    · simp
    · rw [pick]
      omega

#print axioms swap_one

end Cut.MixRepair
