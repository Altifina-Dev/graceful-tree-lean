import Cut.WidePathStem

/-!
Prescribe the two endpoints of the unique connection and their
extensions. All the remaining marked paths will be free covers.
-/

namespace Cut.Join.One

open List G57

variable {N k n₁ n₂ A F H K D h : ℕ} {u : Layout (2*k-1) N n₁ n₂ A 0}
    {L : ChainLengths 1} {p : SkeletonShape 1} {b : Bool}

def link (N : ℕ) (b : Bool) : Link := ⟨⟨false,0,2⟩,⟨true,0,1+b.toNat⟩,N⟩
def ends (i j : ℕ) (x : Option (Fin 1)) := x.elim j (fun _ => i)
def stems (es fs : List Edge) : Paths := fun s _ => if s then fs else es

theorem single (root : p.Rooted) (order : L.order = N+1) :
    p 0 = none ∧ L.len 0 = N := by
  obtain ⟨d,lt⟩ := root
  constructor
  · cases e : p 0 with
    | none => rfl
    | some j =>
      have : j = 0 := Subsingleton.elim _ _
      subst j
      exact (lt_irrefl _ (lt _ _ e)).elim
  · simpa [ChainLengths.order] using order

theorem prescribed {i j : ℕ} {es fs : List Edge} (o : AtEnd u false true F i es)
    (a : AtEnd u true b H j fs) (root : p.Rooted) (order : L.order = N+1)
    (par : N%2 = b.toNat) (long : K*h ≤ N) (len : 2 ≤ D*h) :
    Prescribed u (used k F true) (used k H b) L p K D h 0 [link N b] [] []
      (ends i j) [] (fun _ => 0) (fun _ => []) (stems es fs) (fun _ _ => []) := by
  obtain ⟨parent,chain⟩ := single root order
  have eq : stemEdges (stems es fs) (link N b) = es ++ fs := rfl
  have hit : (es ++ fs).filter (missed u.cut) = [] := by
    rw [filter_append,o.crossed,a.crossed,append_nil]
  have hw : es.map Prod.fst ++ [u.mark false 0] = i :: es.map Prod.snd := o.walk.symm
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  refine ⟨?_,by simp,by simp,?_,⟨?_,?_,by simp [stock,tagged]⟩,?_,?_,?_,?_,?_,?_,?_,
    by simp,?_,?_,by simp⟩
  · change [(0 : Fin 1)].Perm (finRange 1)
    exact Perm.of_eq (by decide)
  · intro l hl
    have hl : l = 0 := by simpa using hl
    subst l
    exact chain.symm
  · intro l hl
    have hl : l = 0 := by simpa using hl
    subst l
    exact ⟨o.walk,o.length⟩
  · intro l hl
    have hl : l = 0 := by simpa using hl
    subst l
    rw [parent]
    exact ⟨a.walk,a.length⟩
  · simp only [flatMap_nil,map_nil,nil_append,oldPoints,flatMap_cons,stock,tagged,append_nil]
    change (j :: (es.map Prod.fst ++ [u.mark false 0] ++ fs.map Prod.snd)).Perm _
    rw [hw]
    refine Perm.trans ?_ (o.labels.append a.labels)
    rw [perm_iff_count]
    intro x
    simp only [count_cons,count_append]
    omega
  · simp only [flatMap_nil,oldEdges,stock,tagged,map_nil,nil_append,flatMap_cons,
      append_nil,eq,map_append,o.paid,a.paid]
    exact Perm.rfl
  · simp only [flatMap_nil,oldEdges,stock,tagged,map_nil,nil_append,flatMap_cons,
      append_nil,eq,hit,length_nil]
  · rw [o.indices]
    exact Perm.rfl
  · rw [a.indices]
    exact Perm.rfl
  · intro l _
    change L.len 0 % 2 = (shade u.cut i + shade u.cut (ends i j (p 0))) % 2
    rw [chain,parent,o.color]
    change N%2 = (0+shade u.cut j)%2
    rw [a.color,par]
    cases b <;> rfl
  · intro c hc
    rw [mem_singleton.mp hc,eq]
    exact hit
  · intro c hc
    rw [mem_singleton.mp hc]
    exact long
  · intro c hc
    rw [mem_singleton.mp hc]
    exact ⟨len,show 1+b.toNat ≤ _ by omega⟩

#print axioms prescribed

end Cut.Join.One
