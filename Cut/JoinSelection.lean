import Cut.JoinPieces
import Cut.JoinStrips

/-!
The selected connections and their initial lengths. The split determines
the side of each incidence and the number of marks needed by each opening.
Once the incidence paths are placed, the links used by the geometric
joining lemma are determined without choosing any pairings.
-/

namespace Cut.Join

open List Exchange G57

variable {m q n : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {short : List (Fin m)} {name : ℕ → Fin m}

structure Selection (L : ChainLengths m) (p : SkeletonShape m) (q : ℕ)
    (side color : Principal m → Bool) (cut : Fin m)
    (front : List (Fin m)) (n : ℕ) (name : ℕ → Fin m) : Prop extends
      Division L p q side color cut where
  split : (front ++ (range n).map name).Perm (finRange m)
  small_chain : ∀ i ∈ front, L.len i < q
  long : ∀ j < n, q ≤ L.len (name j)
  found : ∃ j < n, name j = cut

theorem select_at_scale {G B N K h : ℕ} (hr : p.Rooted) (order : L.order = N+1)
    (fit : Scale.Fits G B m N h) (hm : 0 < m) (hK : K ≤ G*B) :
    ∃ side color cut short n name, Selection L p (K*h) side color cut short n name := by
  obtain ⟨side,color,cut,d⟩ := divide_at_scale hr order fit hm hK
  obtain ⟨short,n,name,hs,h₁,h₂,h₃⟩ := enumerate_chains d
  exact ⟨side,color,cut,short,n,name,d,hs,h₁,h₂,h₃⟩

abbrev Ends := ℕ → Bool → ℕ

def catchAt (stem : Paths) (s : Bool) (x : ℕ) : Incidence :=
  ⟨s,x,(stem s x).length⟩

def makeLink (L : ChainLengths m) (p : SkeletonShape m) (side : Principal m → Bool)
    (name : ℕ → Fin m) (keys : Ends) (stem : Paths) (j : ℕ) : Link :=
  ⟨catchAt stem (side (some (name j))) (keys j false),
   catchAt stem (side (p (name j))) (keys j true),L.len (name j)⟩

def links (L : ChainLengths m) (p : SkeletonShape m) (side : Principal m → Bool)
    (n : ℕ) (name : ℕ → Fin m) (keys : Ends) (stem : Paths) :=
  (range n).map (makeLink L p side name keys stem)

variable (keys : Ends) (stem : Paths)

theorem links_length : (links L p side n name keys stem).length = n := by
  rw [links,length_map,length_range]

theorem links_at {j : ℕ} (hj : j < n) :
    item (links L p side n name keys stem) j = makeLink L p side name keys stem j := by
  rw [item,links,getElem?_eq_getElem (by simp [hj]),getElem_map,getElem_range]
  rfl

namespace Selection

variable (sel : Selection L p q side color cut short n name)
include sel

theorem mark_count :
    ((links L p side n name keys stem).flatMap (Link.marks true)).length = 1 ∧
    ((links L p side n name keys stem).flatMap (Link.marks false)).length = 2*n-1 := by
  have count (ls : List ℕ) (valid : ∀ j ∈ ls, j < n) :
      let cs := ls.map (makeLink L p side name keys stem)
      (cs.flatMap (Link.marks true)).length = List.count cut (ls.map name) ∧
      (cs.flatMap (Link.marks true)).length + (cs.flatMap (Link.marks false)).length =
        2*ls.length := by
    induction ls with
    | nil => simp
    | cons j ls ih =>
      obtain ⟨hj,hl⟩ := forall_mem_cons.mp valid
      obtain ⟨ha,hb⟩ := ih hl
      dsimp only at ha hb ⊢
      rw [map_cons,flatMap_cons,flatMap_cons,length_append,length_append,map_cons,count_cons,
        length_cons]
      have h₁ := sel.long j hj
      by_cases he : name j = cut
      · have ne := sel.separated
        cases h₂ : side (some cut) <;> cases h₃ : side (p cut) <;>
          simp [he,makeLink,catchAt,Link.marks,Incidence.marks,h₂,h₃,-length_flatMap]
            at ne ⊢ <;> omega
      · obtain ⟨h₂,h₃⟩ := sel.others _ he h₁
        simp [makeLink,catchAt,Link.marks,Incidence.marks,he,h₂,h₃,-length_flatMap]
        omega
  obtain ⟨j,hj,hc⟩ := sel.found
  have once := count_eq_one_of_mem (sel.split.symm.nodup (nodup_finRange m)).of_append_right
    (mem_map.mpr ⟨j,mem_range.mpr hj,hc⟩)
  obtain ⟨ha,hb⟩ := count (range n) (fun _ hm => mem_range.mp hm)
  rw [once] at ha
  rw [length_range] at hb
  unfold links
  exact ⟨ha,by omega⟩

theorem short_side (i : Fin m) (hi : i ∈ short) : side (some i) = side (p i) :=
  sel.short i (sel.small_chain i hi)

theorem target_bound (c : Link) (hc : c ∈ links L p side n name keys stem) : q ≤ c.target := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hc
  exact sel.long j (mem_range.mp hj)

end Selection

#print axioms select_at_scale
#print axioms Selection.mark_count

def principals (tip : Principal m → ℕ) :=
  tip none :: (finRange m).map (fun i => tip (some i))

def interiors (w : Fin m → List Edge) (short : List (Fin m)) :=
  short.flatMap (fun i => ((w i).map Prod.fst).tail)

def stemVertices (stem : Paths) (c : Link) :=
  (twig stem c.left).map Prod.snd ++ (twig stem c.right).map Prod.snd

variable {k n₁ n₂ N A B K D h r : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {xs ys : List Aux} {tip : Principal m → ℕ} {w : Fin m → List Edge}
    {o i : Used} {aux : Paths} {cs : List Link}

theorem point_inventory
    (hs : (short ++ (range cs.length).map name).Perm (finRange m))
    (hw : ∀ t ∈ short, Walk (tip (some t)) (tip (p t)) (w t))
    (hw' : ∀ t ∈ short, 0 < (w t).length)
    (hf : Forest u stem aux cs xs ys (fun j => tip (some (name j))) (fun j => tip (p (name j)))) :
    (tip none :: ((short.flatMap w).map Prod.fst ++ oldPoints u stem aux cs xs ys)).Perm
      (principals tip ++ interiors w short ++ cs.flatMap (stemVertices stem) ++
        (stock xs ys).flatMap (points u aux)) := by
  let atTip := fun i : Fin m => tip (some i)
  have short_eq : ((short.flatMap w).map Prod.fst).Perm
      (short.map atTip ++ interiors w short) := by
    rw [map_flatMap,interiors]
    refine Perm.trans (Perm.of_eq ?_) (map_append_flatMap_perm _ _ _).symm
    apply flatMap_congr
    intro t ht
    cases e : w t with
    | nil => have := hw' t ht; simp [e] at this
    | cons a as' =>
      have he : a.1 = tip (some t) := by
        have hn := hw' t ht
        rw [e] at hn
        have hwalk := hw t ht
        rw [e] at hwalk
        exact hwalk.first hn
      simp only [map_cons,tail_cons,he,atTip]
  have stem_eq : (cs.flatMap (stemLabels u stem)).Perm
      (((range cs.length).map name).map atTip ++ cs.flatMap (stemVertices stem)) := by
    have he := indexed_map cs id
    rw [map_id] at he
    have h₁ := congrArg (List.flatMap (stemLabels u stem)) he
    have h₂ := congrArg (List.flatMap (stemVertices stem)) he
    simp only [flatMap_map,id_eq] at h₁ h₂
    rw [← h₁,← h₂,map_map]
    refine Perm.trans (Perm.of_eq ?_) (map_append_flatMap_perm _ _ _).symm
    apply flatMap_congr
    intro j hj
    have hw := (hf.left j (mem_range.mp hj)).1
    unfold Walk at hw
    rw [stemLabels,← hw,cons_append]
    rfl
  rw [oldPoints,principals]
  refine (short_eq.append (stem_eq.append_right _) |>.cons _).trans ?_
  have he := hs.map atTip
  rw [map_append] at he
  refine Perm.trans ?_ ((((he.cons _).append_right _).append_right _).append_right _)
  rw [perm_iff_count]
  intro z
  simp only [count_cons,count_append]
  omega

#print axioms point_inventory

def attached (p : SkeletonShape m) (name : ℕ → Fin m) (j : ℕ) (right : Bool) :=
  if right then p (name j) else some (name j)

structure Stems (u : Layout (2*k-1) N n₁ n₂ A B) (p : SkeletonShape m)
    (side : Principal m → Bool) (n : ℕ) (name : ℕ → Fin m) (keys : Ends)
    (stem : Paths) (tip : Principal m → ℕ) (bound : ℕ) : Prop where
  walk : ∀ j < n, ∀ b,
    let v := attached p name j b
    Walk (tip v) (u.mark (side v) (keys j b)) (stem (side v) (keys j b))
  length : ∀ j < n, ∀ b,
    (stem (side (attached p name j b)) (keys j b)).length ≤ bound
  crossing : ∀ j < n, ∀ b,
    (stem (side (attached p name j b)) (keys j b)).filter (missed u.cut) = []

theorem Selection.prescribe (sel : Selection L p (K*h) side color cut short n name)
    (cs_eq : cs = links L p side n name keys stem)
    (shade_eq : ∀ v, shade u.cut (tip v) = (color v).toNat)
    (stems : Stems u p side n name keys stem tip (D*h))
    (size : ∀ t ∈ short, (w t).length = L.len t)
    (walk : ∀ t ∈ short, Walk (tip (some t)) (tip (p t)) (w t))
    (paths : ∀ z ∈ stock xs ys, original u aux z)
    (outer : (available cs xs false).Perm (offsets u false o))
    (inner : (available cs ys true).Perm (offsets u true i))
    (labels : (principals tip ++ interiors w short ++ cs.flatMap (stemVertices stem) ++
      (stock xs ys).flatMap (points u aux)).Perm (o.labels u false ++ i.labels u true))
    (paid : ((short.flatMap w ++ oldEdges stem aux cs xs ys).map gap).Perm
      (o.paid N false ++ i.paid N true))
    (exceptions : ((short.flatMap w ++ oldEdges stem aux cs xs ys).filter (missed u.cut)).length = r)
    (outPaths : ∀ x ∈ xs, (piece aux (false,x)).filter (missed u.cut) = [])
    (bound : ∀ x ∈ xs ++ ys, 0 < x.value ∧ x.value ≤ D*h) :
    Prescribed u o i L p K D h r cs xs ys tip short name w stem aux := by
  subst cs
  let cs := links L p side n name keys stem
  have split : (short ++ (range cs.length).map name).Perm (finRange m) := by
    rw [show cs.length = n from links_length _ _]
    exact sel.split
  have forest : Forest u stem aux cs xs ys (fun j => tip (some (name j)))
      (fun j => tip (p (name j))) := by
    refine ⟨?_,?_,paths⟩
    · intro j hj
      rw [show cs.length = n from links_length _ _] at hj
      rw [show item cs j = _ from links_at keys stem hj]
      exact ⟨stems.walk j hj false,rfl⟩
    · intro j hj
      rw [show cs.length = n from links_length _ _] at hj
      rw [show item cs j = _ from links_at keys stem hj]
      exact ⟨stems.walk j hj true,rfl⟩
  have pos (t : Fin m) (ht : t ∈ short) : 0 < (w t).length := by rw [size _ ht]; exact L.pos _
  refine ⟨split,size,walk,?_,forest,(point_inventory stem split walk pos forest).trans labels,
    paid,exceptions,outer,inner,?_,?_,outPaths,sel.target_bound keys stem,?_,bound⟩
  · intro j hj
    rw [links_length] at hj
    rw [links_at keys stem hj]
    rfl
  · intro j _
    rw [shade_eq,shade_eq]
    exact sel.parity _
  · intro c hc
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hc
    rw [stemEdges,filter_append]
    exact congrArg₂ (· ++ ·) (stems.crossing j (mem_range.mp hj) false)
      (stems.crossing j (mem_range.mp hj) true)
  · intro c hc
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hc
    exact ⟨stems.length j (mem_range.mp hj) false,stems.length j (mem_range.mp hj) true⟩

#print axioms Selection.prescribe

end Cut.Join
