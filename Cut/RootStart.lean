import Cut.RootSchedule

/-!
The initial cut creates the head of the lightest suffix.
The start of the first block in tree order is labeled above
all possible debts throughout the construction.
-/

namespace Cut.Root.Scaffold

open G57 List Rows

variable {V : Type*} [Fintype V] {S : Scaffold V} {R : Rooting V} {a : V → Forest V}
    {s : ℕ}

theorem Plan.start (b : S.Plan R a s) : S.Ready R a s := by
  obtain ⟨ws,pm,ord⟩ := weight_order a S.blocks
  rcases ws with _ | ⟨w,ws⟩
  · have := pm.length_eq
    simp [blocks] at this
  have large := b.small
  let F := factor*s
  let H := 10000*F
  have room : ample F [H] := ample_of_count (s := s) (by simp; omega) le_rfl
  obtain ⟨x,hl,hu,hd,hf⟩ := triple_fresh _ room (h := H) (by unfold H; omega)
  let rs : Rows V := [(S.pilot,H),(S.loan,x),(S.top,H-x),(w.a,H-2*x)]
  have fr : Fresh [] (values rs) := by
    have single : Fresh [] [H] := ⟨by simp,by simp⟩
    exact (single.combine hf).permute (perm_append_comm (l₁ := triple H x) (l₂ := [H]))
  have high : ∀ i ∈ values rs, High (factor*s) i := by
    have d : modulus ∣ H := by unfold H F factor modulus; omega
    have da := Nat.dvd_sub d hd
    have db := Nat.dvd_sub d (dvd_mul_of_dvd_right hd 2)
    change ∀ i ∈ [H,x,H-x,H-2*x], High F i
    simp [High,d,da,db,hd]
    unfold H
    omega

  have issued : Issued R.parent a (factor*s) rs [] := by
    simpa using (Issued.empty R.parent a (factor*s)).add fr high
  have state : S.Prefix R a s [] [(w,H-2*x)] rs [] [x] := by
    refine ⟨issued,?_,by simp,⟨H-x,by simp [rs],?_⟩,rfl,
      forall_mem_singleton.mpr hu,Perm.refl _,?_⟩
    · simp [marks,rs]
    · change 3*F ≤ H-x
      unfold H
      omega
    · intro f hz fit
      obtain ⟨hp,hl',ht⟩ := b.valid.initial
      simp only [fits,rs,forall_mem_cons] at fit
      obtain ⟨fp,fl,ft,_⟩ := fit
      have pay : (S.trio ++ ([] : List (Block V)).flatMap Block.tail).map (due R.parent f) =
          [H,H-x,H-2*x] := by
        simp [trio,due,hp,hl',ht,hz,fp,fl,ft,Nat.dist]
        unfold H
        omega
      rw [pay]
      exact Perm.swap x H [H-x,H-2*x]
  have pos : S.Order [] [(w,H-2*x)] ws := by
    refine ⟨pm,rfl,?_⟩
    have hc := pm.length_eq
    rw [blocks,length_cons,length_cons] at hc
    exact (Nat.succ.inj hc).symm ▸ b.valid.triples
  apply b.schedule pos ord _ state (by simp [book,values,rs])
  refine ⟨?_,trivial⟩
  change 9994*F ≤ H-2*x + 12*((factor*S.rate s)*0)
  rw [Nat.mul_zero]
  unfold H
  omega

#print axioms Plan.start

end Cut.Root.Scaffold
