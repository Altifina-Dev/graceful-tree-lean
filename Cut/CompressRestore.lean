import Cut.CompressTasks

/-!
For a link whose interior is nonempty, restore the edge in
twelve-vertex steps, and then restore the omitted branches
on those vertices. Its endpoints avoid all protected sites.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

structure Aligned (K B : Finset V) (f : V → Anchor) (a Q : ℤ) (I : ℕ) : Prop where
  bound : ∀ z ∈ K, mag (f z).x ≤ I ∧ (4 : ℤ) ∣ (f z).x
  high : ∀ z ∈ K, z ∉ B → (f z).high = true ∧ (f z).x ≠ 0
  inj : ∀ x ∈ K, ∀ y ∈ K, old f a Q x = old f a Q y → x = y

variable {R : Rooting V} {K B : Finset V} {f : V → Anchor} {a Q : ℤ} {I : ℕ}
    {l : Link V} {ls : List (Link V)} {off : V → List V}

theorem Aligned.valid {k : ℕ} {fs : List (Forest .fresh)}
    (d : Aligned K B f a Q I) (r : R.root ∈ B) (safe : l.Safe R.parent B)
    (low : l.bot ∈ K) (up : l.top ∈ K) (ne : l.via ≠ []) (count : fs.length = 12*k) :
    (Order.shorten (f l.bot) (f l.top) k fs).valid I := by
  obtain ⟨hl,dl⟩ := d.bound _ low
  obtain ⟨hu,du⟩ := d.bound _ up
  obtain ⟨nr,nl⟩ := safe.2.2 ne
  obtain ⟨el,x⟩ := d.high _ low nl
  obtain ⟨er,y⟩ := d.high _ up nr

  refine ⟨hl,hu,el.trans er.symm,x,y,?_,dl,du,count⟩
  intro eq
  have fall := Link.lower safe (fun e => nl (e.symm ▸ r))
  have he := d.inj _ low _ up (by simp [old,Anchor.label,el,er,eq])
  exact fall.ne (congrArg R.depth he.symm)

theorem Task.link (d : Aligned K B f a Q I) (r : R.root ∈ B)
    (safe : l.Safe R.parent B) (low : l.bot ∈ K) (up : l.top ∈ K)
    (can : ∀ z ∈ l.via, Can R z (off z) .fresh) :
    Task R K f a Q I [l] (omitted off l) := by
  by_cases ne : l.via = []
  · refine ⟨[],[],by simp [omitted,ne],rfl,by simp,?_⟩
    intro L h g keep _
    cases h
    have e := safe.1
    rw [Link.route,ne] at e
    have eq : R.parent l.bot = l.top := e.1
    simp [price,ends,cost,eq,keep _ low,keep _ up]
  obtain ⟨k,len⟩ := safe.2.1
  obtain ⟨zs,pm,w⟩ := weave len
  obtain ⟨ys,py,fs,e⟩ := decorate (xs := zs)
    (fun z hz => can z (pm.subset hz))
  have size := e.size.trans (pm.length_eq.trans len)
  refine ⟨[Order.shorten (f l.bot) (f l.top) k fs],zs ++ ys,
    pm.append (py.trans (pm.flatMap_right _)),?_,
    forall_mem_singleton.mpr (d.valid r safe low up ne size),?_⟩
  · simp [nodes,Order.size,e.count,pm.length_eq,len]
  intro L h g keep read
  cases single_run h with
  | shorten chain sub middle =>
    rename_i X C u v

    have length : X.length = zs.length := chain.size.trans (pm.length_eq.trans len).symm
    obtain ⟨rx,ry⟩ := read.split length
    have pay := e.pay sub _ _ _ rx ry
    have via := w chain _ _ _ rx
    rw [middle] at via
    have path := Up.actual safe.1 g
    rw [keep _ low,keep _ up] at path
    have route : ((l.bot :: zs).map (cost R g)).Perm
        (X.map (Edge.length a Q) ++ [price f a Q (ends l)]) :=
      ((pm.cons _).map _).trans ((Perm.of_eq path).trans via)
    change ((l.bot :: (zs ++ ys)).map (cost R g)).Perm
      ([price f a Q (ends l)] ++ (X ++ C).map (Edge.length a Q))
    rw [← cons_append,map_append,pay,map_append,← append_assoc]
    exact (route.trans perm_append_comm).append_right _

theorem Task.links (d : Aligned K B f a Q I) (r : R.root ∈ B)
    (safe : ∀ l ∈ ls, l.Safe R.parent B)
    (mem : ∀ l ∈ ls, l.bot ∈ K ∧ l.top ∈ K)
    (can : ∀ l ∈ ls, ∀ z ∈ l.via, Can R z (off z) .fresh) :
    Task R K f a Q I ls (ls.flatMap (omitted off)) := by
  induction ls with
  | nil => exact empty
  | cons l ls ih =>
    obtain ⟨c,s⟩ := forall_mem_cons.mp safe
    obtain ⟨x,u⟩ := forall_mem_cons.mp mem
    obtain ⟨y,v⟩ := forall_mem_cons.mp can
    exact (link d r c x.1 x.2 y).append (ih s u v)

#print axioms Task.links

end Cut.Compress
