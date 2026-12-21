import Cut.CompressWeave

/-!
Prescribe the fresh branch programs at the vertices of a restored
path. They are read after the two arms have reached the middle.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

structure Decorates (R : Rooting V) (xs ys : List V) (fs : List (Forest .fresh)) : Prop where
  size : fs.length = xs.length
  count : weight fs = ys.length
  pay : ∀ {L C : List Edge}, Attached fs (L.map Edge.dst) C → ∀ g a Q,
    Reads g a Q xs L → Reads g a Q ys C → ys.map (cost R g) = C.map (Edge.length a Q)

theorem decorate {R : Rooting V} {xs : List V} {off : V → List V}
    (can : ∀ x ∈ xs, Can R x (off x) .fresh) :
    ∃ ys : List V, ys.Perm (xs.flatMap off) ∧ ∃ fs, Decorates R xs ys fs := by
  induction xs with
  | nil =>
    refine ⟨[],Perm.refl [],[],rfl,rfl,?_⟩
    intro L C h
    cases L <;> cases h
    intros
    rfl
  | cons x xs ih =>
    obtain ⟨u,v⟩ := forall_mem_cons.mp can
    obtain ⟨s,zs,pm,ok⟩ := u
    obtain ⟨ys,py,fs,g⟩ := ih v
    refine ⟨zs ++ ys,pm.append py,s::fs,?_,?_,?_⟩
    · simp [g.size]
    · simp only [weight,map_cons,sum_cons,length_append,ok.1]
      exact congrArg (zs.length + ·) g.count

    · intro L C h f a Q read ext
      cases L with
      | nil => cases h
      | cons e L =>
        rw [map_cons] at h
        cases h with
        | cons i j =>
          obtain ⟨eq,r⟩ := List.cons.inj read
          obtain ⟨front,back⟩ := ext.split (i.size.trans ok.1)
          rw [map_append,map_append,ok.2 i f a Q eq front,g.pay j f a Q r back]

theorem split_run {rs ts : List Order} {L : List Edge} (h : Run (rs ++ ts) L) :
    ∃ B C, L = B ++ C ∧ Run rs B ∧ Run ts C := by
  induction rs generalizing L with
  | nil => exact ⟨[],L,rfl,.nil,h⟩
  | cons r rs ih =>
    rw [cons_append] at h
    cases h with
    | cons h ht =>
      obtain ⟨B,C,rfl,u,v⟩ := ih ht
      exact ⟨_,_,(append_assoc ..).symm,.cons h u,v⟩

theorem single_run {r : Order} {L : List Edge} (h : Run [r] L) : Restored r L := by
  cases h with
  | cons x y => cases y; simpa using x

theorem nodes_append (rs ts : List Order) : nodes (rs ++ ts) = nodes rs + nodes ts := by
  simp [nodes]

#print axioms decorate

end Cut.Compress
