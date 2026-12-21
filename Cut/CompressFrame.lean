import Cut.CompressOutside

/-!
Choose all extra retained vertices simultaneously and account
for every vertex that will be restored by an order.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

structure Patches (R : Rooting V) (off : V → List V) (vs es : List V) (ts : Roots V) : Prop where
  cover : (es ++ branches ts).Perm (vs.flatMap off)
  parents : ∀ x ∈ es, R.parent x ∈ es ++ vs
  bound : es.length ≤ 2*vs.length
  keys : (ts.map Prod.fst).Perm (es ++ vs)
  ready : ∀ t ∈ ts, Ready R t.1 t.2

variable {R : Rooting V} {A S B : Finset V} {off : V → List V}
    {vs es : List V} {ts : Roots V}

theorem patch (h : ∀ z ∈ vs, Below R z (off z)) :
    ∃ es ts, Patches R off vs es ts := by
  classical
  induction vs with
  | nil => exact ⟨[],[],Perm.refl [],by simp,le_refl _,Perm.refl [],by simp⟩
  | cons z vs ih =>
    obtain ⟨v,u⟩ := forall_mem_cons.mp h
    obtain ⟨main,rs,e⟩ := v.options.2
    obtain ⟨es,ts,p⟩ := ih u
    refine ⟨rs.map Prod.fst ++ es,(z,main)::(rs ++ ts),?_,?_,?_,?_,?_⟩
    · rw [flatMap_cons]
      apply Perm.trans _ (e.cover.append p.cover)
      rw [perm_iff_count]
      intro x
      simp only [branches,flatMap_cons,flatMap_append,count_append]
      omega

    · intro x hx
      rcases mem_append.mp hx with hx | hx
      · have := e.above _ hx
        simp only [mem_cons,mem_append] at this ⊢
        tauto
      · have := p.parents _ hx
        simp only [mem_cons,mem_append] at this ⊢
        tauto
    · have := e.count
      have := p.bound
      rw [length_append,length_map,length_cons]
      omega
    · rw [map_cons,map_append]
      apply ((p.keys.append_left _).cons _).trans
      rw [perm_iff_count]
      intro x
      simp only [count_cons,count_append]
      omega
    · exact forall_mem_cons.mpr ⟨e.center,forall_mem_append.mpr ⟨e.extra,p.ready⟩⟩

def omitted (off : V → List V) (l : Link V) :=
  l.via ++ l.via.flatMap off

def missing (off : V → List V) (ls : List (Link V)) (ts : Roots V) :=
  ls.flatMap (omitted off) ++ branches ts

structure Frame [Fintype V] (R : Rooting V) (B : Finset V)
    (off : V → List V) (ls : List (Link V)) (ts : Roots V) : Prop where
  cover : (ls.map Link.bot ++ missing off ls ts).Perm Finset.univ.toList
  keep : ∀ x ∈ B, x ∈ ls.map Link.bot
  closed : Closed ls
  safe : ∀ l ∈ ls, l.Safe R.parent B
  stems : ∀ l ∈ ls, ∀ z ∈ l.via, Can R z (off z) .fresh
  keys : (ts.map Prod.fst).Perm (ls.map Link.bot)
  ready : ∀ t ∈ ts, Ready R t.1 t.2

variable {ls : List (Link V)}

theorem tidy (ls : List (Link V)) (off : V → List V) :
    (ls.map Link.bot ++ ls.flatMap (omitted off) ++ (ls.map Link.bot).flatMap off).Perm
      (ls.flatMap Link.route ++ (ls.flatMap Link.route).flatMap off) := by
  classical
  rw [perm_iff_count]
  intro x
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [map_cons,flatMap_cons,flatMap_append,Link.route,omitted,
      count_append,count_cons] at ih ⊢
    omega

theorem plain_omitted (p : V → V) (off : V → List V) (xs : List V) :
    (xs.map (Link.plain p)).flatMap (omitted off) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [map_cons,flatMap_cons,ih]
    rfl

theorem make_frame [Fintype V] (b : Base R A B ls) (h : Spine R S A) :
    ∃ off us ts, Frame R B off us ts ∧ us.length ≤ 3*ls.length := by
  classical
  obtain ⟨off,ho,pm⟩ := h.forests
  have bi (l : Link V) (hl : l ∈ ls) (x) (hx : x ∈ l.route) : Below R x (off x) :=
    ho _ (Finset.mem_toList.mp (b.cover.subset (mem_flatMap.mpr ⟨l,hl,hx⟩)))
  have good (z : V) (hz : z ∈ ls.map Link.bot) : Below R z (off z) := by
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hz
    exact bi l hl _ mem_cons_self
  obtain ⟨es,ts,p⟩ := patch good
  let us := es.map (Link.plain R.parent) ++ ls
  have keys : us.map Link.bot = es ++ ls.map Link.bot := by
    rw [show us = _ ++ _ from rfl,map_append,plain_bottoms]

  refine ⟨off,us,ts,⟨?_,?_,?_,?_,?_,keys.symm ▸ p.keys,p.ready⟩,?_⟩
  · have eq : us.flatMap (omitted off) = ls.flatMap (omitted off) := by
      simp only [us,flatMap_append,plain_omitted,nil_append]
    rw [keys,missing,eq]
    apply Perm.trans _ (((tidy ls off).trans (b.cover.append (b.cover.flatMap_right _))).trans pm)
    apply Perm.trans _ (p.cover.append_left _)
    rw [perm_iff_count]
    intro x
    simp only [count_append]
    omega
  · rw [keys]
    exact fun _ hx => mem_append_right _ (b.keep _ hx)
  · intro l hl
    rw [keys]
    rcases mem_append.mp hl with hl | hl
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hl
      exact p.parents x hx
    · exact mem_append_right _ (b.closed _ hl)
  · exact forall_mem_append.mpr ⟨plain_safe_all _ _ _,b.safe⟩
  · intro l hl z hz
    rcases mem_append.mp hl with hl | hl
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp hl
      exact (not_mem_nil hz).elim
    · exact (bi l hl _ (mem_cons_of_mem _ hz)).options.1
  · have := p.bound
    rw [length_map] at this
    unfold us
    rw [length_append,length_map]
    omega

#print axioms make_frame

end Cut.Compress
