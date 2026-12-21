import Cut.CompressRestore

/-!
Run all orders, then read the resulting labels on the vertices.
Include the single zero edge at the root on both parent lists.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*}

theorem assign {xs : List V} {ys : List ℤ} (nd : xs.Nodup) (eq : xs.length = ys.length) :
    ∃ g : V → ℤ, xs.map g = ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa using eq.symm
    exact ⟨fun _ => 0,by simp [this]⟩
  | cons z xs ih =>
    cases ys with
    | nil => simp at eq
    | cons t ys =>
      obtain ⟨out,n⟩ := nodup_cons.mp nd
      obtain ⟨g,hg⟩ := ih n (Nat.succ.inj eq)
      have read (x) (hx : x ∈ xs) : Function.update g z t x = g x :=
        Function.update_of_ne (fun he : x = z => out (he ▸ hx)) ..
      exact ⟨Function.update g z t,by rw [map_cons,map_congr_left read,hg,Function.update_self]⟩

variable {R : Rooting V} {K B : Finset V} {T : Rooting ↥K} {f : V → Anchor} {a Q : ℤ}
    {I : ℕ} {ls : List (Link V)} {off : V → List V} {ts : Roots V}

theorem Reduced.prices (r : Reduced R B K T ls) :
    ((ls.map ends).map (price f a Q)).Perm
      (Finset.univ.toList.map (cost T (fun x => old f a Q x.val))) := by
  simpa only [map_map,Function.comp_def,price,cost] using r.table.map (price f a Q)

theorem Reduced.all (r : Reduced R B K T ls) (z : V) :
    z ∈ K ↔ z ∈ ls.map Link.bot := by
  rw [r.keys.mem_iff,mem_map]
  exact ⟨fun hz => ⟨⟨z,hz⟩,by simp,rfl⟩,by rintro ⟨x,_,rfl⟩; exact x.property⟩

variable [Fintype V]

theorem Frame.tasks (h : Frame R B off ls ts) (r : Reduced R B K T ls)
    (base : R.root ∈ B) (d : Aligned K B f a Q I) :
    Task R K f a Q I ls (missing off ls ts) := by
  have roots : ∀ z ∈ ts, z.1 ∈ K :=
    fun z hz => (r.all z.1).mpr (h.keys.subset (mem_map_of_mem hz))
  have links := Task.links d base h.safe (fun _ hl => r.in_base hl) h.stems
  simpa only [append_nil,missing] using links.append (Task.roots roots h.ready d.bound)

def Rebuild (R : Rooting V) (K : Finset V) (T : Rooting ↥K)
    (a Q : ℤ) (I : ℕ) (g₀ : ↥K → ℤ) :=
  ∃ rs : List Order, (∀ r ∈ rs, r.valid I) ∧ nodes rs = Fintype.card V - K.card ∧
    ∀ L, Run rs L → ∃ g : V → ℤ, (∀ z : ↥K, g z.val = g₀ z) ∧
      (Finset.univ.toList.map g).Perm (Finset.univ.toList.map g₀ ++
        L.map (Edge.atLabel a Q)) ∧
      (Finset.univ.toList.map (cost R g)).Perm
        (Finset.univ.toList.map (cost T g₀) ++ L.map (Edge.length a Q))

theorem Frame.rebuild (h : Frame R B off ls ts) (r : Reduced R B K T ls)
    (base : R.root ∈ B) (d : Aligned K B f a Q I) :
    Rebuild R K T a Q I (fun z => old f a Q z.val) := by
  obtain ⟨rs,ys,pm,n,valid,pay⟩ := h.tasks r base d
  have full := (pm.append_left _).trans h.cover
  have total := full.length_eq
  rw [length_append,length_map,Finset.length_toList,Finset.card_univ,← r.count] at total
  refine ⟨rs,valid,by omega,?_⟩
  intro L run
  let oldList := ls.map Link.bot
  let labels := oldList.map (old f a Q)
  have size : (oldList ++ ys).length = (labels ++ L.map (Edge.atLabel a Q)).length := by
    simp [labels,run.size,n]
  obtain ⟨g,read⟩ := assign (full.symm.nodup (Finset.nodup_toList _)) size
  rw [map_append] at read
  obtain ⟨fixed,new⟩ := append_inj read (by simp [labels,oldList])
  have keep : agrees K f a Q g :=
    fun z hz => map_inj_left.mp fixed _ ((r.all z).mp hz)
  refine ⟨g,fun x => keep _ x.property,?_,?_⟩
  · apply (full.symm.map _).trans
    rw [map_append,new]
    apply Perm.append_right
    rw [show (ls.map Link.bot).map g = labels from fixed]
    simpa only [labels,oldList,map_map,Function.comp_def] using r.keys.map (old f a Q)
  · exact (full.symm.map _).trans ((pay run g keep new).trans (r.prices.append_right _))

#print axioms Frame.rebuild

end Cut.Compress
