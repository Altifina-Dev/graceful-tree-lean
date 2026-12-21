import Cut.FineOpenBase

/-!
Extending the two prescribed forests by crossing paths does not change
the set of exceptional edges. Empty exceptional data require only the
ordinary opening conclusion with zero exceptions.
-/

namespace Cut.Join

open List Exchange G57

variable {m k n₁ n₂ N A B K D C h r Z : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {cs : List Link} {xs ys : List Aux} {L : ChainLengths m} {p : SkeletonShape m}
    {stem aux b : Paths} {tip : Option (Fin m) → ℕ} {short : List (Fin m)}
    {name : ℕ → Fin m} {w : Fin m → List Edge} {o i : Used} {ps qs : List Path}

theorem Fine.extend (fine : Fine u.cut r ys aux) (hi : Fills u true (D*h) i qs)
    (ex : Extension u xs ys ps qs aux b) :
    Fine u.cut r (ys ++ added u true qs) b := by
  have keep (y : Aux) (hy : y ∈ ys) : piece b (true,y) = piece aux (true,y) :=
    ex.old _ (mem_append_right _ (mem_map.mpr ⟨y,hy,rfl⟩))
  have free (y : Aux) (hy : y ∈ added u true qs) :
      (piece b (true,y)).filter (missed u.cut) = [] := by
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    simp only [piece,ex.inner q hq,hi.crossed hq]
  have eq : (((ys ++ added u true qs).flatMap fun y => piece b (true,y)).filter (missed u.cut)) =
      ((ys.flatMap fun y => piece aux (true,y)).filter (missed u.cut)) := by
    rw [flatMap_append,flatMap_congr keep,filter_append]
    rw [filter_flatMap (l := added u true qs),flatMap_eq_nil_iff.mpr free,append_nil]
  refine ⟨?_,by rw [eq]; exact fine.lengths,by rw [eq]; exact fine.balanced,
    by rw [eq]; exact fine.matching⟩
  intro y hy
  rcases mem_append.mp hy with old | new
  · rw [keep y old]
    exact fine.few y old
  · rw [free y new]
    decide

theorem Prescribed.fine_admits
    (pre : Prescribed u o i L p K D h r cs xs ys tip short name w stem aux)
    (ho : Fills u false (D*h) o ps) (hi : Fills u true (D*h) i qs)
    (hp : 3 ∣ 2*k-1) (size : N ≤ D*k*h) (free : k*h ≤ C*(N+1-n₁-n₂)) (small : n₁+n₂ ≤ Z)
    (fine : Fine u.cut r ys aux) :
    FineAdmits L p C D K N h k r Z := by
  obtain ⟨b,he⟩ := pre.extension ho hi
  exact ⟨n₁,n₂,A,B,u,cs,_,_,stem,b,tip,short,name,w,hp,size,free,small,
    pre.openings ho hi he,pre.conditions ho hi he,fine.extend hi he⟩

theorem WideAdmits.fine_zero (ad : WideAdmits L p C D K N h k 0 Z) :
    FineAdmits L p C D K N h k 0 Z := by
  obtain ⟨n₁,n₂,A,B,u,cs,xs,ys,stem,aux,tip,short,name,w,hp,size,free,small,op,cond⟩ := ad
  refine ⟨n₁,n₂,A,B,u,cs,xs,ys,stem,aux,tip,short,name,w,hp,size,free,small,op,cond,?_⟩
  have empty : ((ys.flatMap fun y => piece aux (true,y)).filter (missed u.cut)) = [] := by
    have exc := op.exceptions
    rw [oldEdges,stock,flatMap_append,filter_append,filter_append,filter_append,
      length_append,length_append,length_append] at exc
    apply length_eq_zero_iff.mp
    simp only [tagged,flatMap_map] at exc
    omega
  refine ⟨?_,by simp [empty],by simp [empty],by simp [empty]⟩
  intro y hy
  rw [filter_flatMap] at empty
  rw [show (piece aux (true,y)).filter (missed u.cut) = [] from flatMap_eq_nil_iff.mp empty y hy]
  decide

#print axioms Prescribed.fine_admits
#print axioms WideAdmits.fine_zero

end Cut.Join
