import Cut.Routing

/-!
Preserving edges through concatenation of passes.

This strengthens the construction of `Acts.compose` in Routing. The two
input families of edges both occur, with the second family translated
by the number of positions used on each side so far. We only need
inclusions because the sums later force uniqueness.
-/

namespace Cut.Exchange

open List

private theorem join_resources {ps ws : List Path} {next : Path → Path}
    {a b k n m : ℕ} {read write : Path → List ℕ} (h : (ps.map next).Perm ws)
    (hx : (ps.flatMap read).Perm (interval a n))
    (hy : (ws.flatMap write).Perm (interval b m))
    (hk : k + b = a + n) :
    (ps.flatMap (fun q => read q ++ (write (next q)).map (k + ·))).Perm
      (interval a (n + m)) := by
  have hz := ((h.flatMap_right write).trans hy).map (k + ·)
  rw [flatMap_map, map_flatMap] at hz
  rw [← interval_join]
  refine (flatMap_append_perm _ _ _).symm.trans (hx.append (hz.trans (Perm.of_eq ?_)))
  rw [interval, map_map, interval, ← hk]
  exact map_congr_left (fun i _ => (Nat.add_assoc k b i).symm)

/-- Concatenate two lists of paths by their intermediate marks. Every
second-round length is charged to the mark reached in the first round. -/
theorem Acts.compose_edges {p r d e : ℕ} {ps ws : List Path} {σ τ len cost : ℕ → ℕ}
    (h : Acts p r d ps σ len) (g : Acts p r e ws τ cost) :
    ∃ ts, Acts p r (d + e) ts (τ ∘ σ) (fun i => len i + cost (σ i)) ∧
      (∀ z ∈ ps.flatMap Path.edges, z ∈ ts.flatMap Path.edges) ∧
      (∀ z ∈ ws.flatMap Path.edges, (d*p + z.1,d*p + z.2) ∈ ts.flatMap Path.edges) := by
  obtain ⟨mark, hm, mark_spec⟩ := g.toCover.by_mark
  let next := fun q : Path => mark (σ q.first)
  let shiftW := fun q : Path => (next q).rename (d * p + ·) (d * p + ·)
  let cat := fun q => Path.follow q (shiftW q)
  have hn : (ps.map next).Perm ws := by
    simpa only [map_map, Function.comp_def] using
      (((h.starts.map σ).trans h.perm).map mark).trans hm
  have spec (q) (hq : q ∈ ps) : next q ∈ ws ∧ (next q).first = σ q.first := by
    have hi := h.starts.subset (mem_map.mpr ⟨q, hq, rfl⟩)
    exact mark_spec _ (mem_range.mp (h.perm.subset (mem_map.mpr ⟨_, hi, rfl⟩)))
  have meet (q) (hq : q ∈ ps) : q.last = (shiftW q).first := by
    rw [show (shiftW q).first = _ from Path.first_rename _ _ _, (spec q hq).2]
    exact (h.action q hq).1
  have first (q) (hq : q ∈ ps) : (cat q).first = q.first := Path.first_follow (meet q hq)
  have action (q) (hq : q ∈ ps) :
      (cat q).last = (d + e) * p + τ (σ q.first) ∧
      (cat q).edges.length = len q.first + cost (σ q.first) := by
    obtain ⟨hw, eq⟩ := spec q hq
    obtain ⟨hw₁, hw₂⟩ := g.action _ hw
    rw [eq] at hw₁ hw₂
    dsimp only [cat]
    rw [Path.last_follow, Path.edges_follow (meet q hq), length_append]
    simp only [shiftW, Path.last_rename, Path.length_rename, hw₁, hw₂, (h.action q hq).2,
      Nat.add_mul, Nat.add_assoc, and_self]
  have perm : ((range p).map (τ ∘ σ)).Perm (range p) := by
    rw [← map_map]
    exact (h.perm.map τ).trans g.perm
  refine ⟨ps.map cat, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, perm, ?_⟩, ?_, ?_⟩
  · rw [map_map]
    exact (Perm.of_eq (map_congr_left first)).trans h.starts
  · rw [map_map]
    have hp := ((h.starts.map (τ ∘ σ)).trans perm).map ((d + e) * p + ·)
    rw [map_map, map_map] at hp
    exact (Perm.of_eq (map_congr_left (fun q hq => (action q hq).1))).trans hp
  · have hx : (ps.flatMap Path.xs).Perm (interval 0 ((d + 1) * p)) := by
      rw [interval_zero]
      exact h.xs
    have hx' := join_resources (k := d * p) hn hx g.toCover.new_xs (by rw [Nat.succ_mul]; omega)
    rw [interval_zero, show (d + 1) * p + e * p = (d + e + 1) * p by
      rw [Nat.succ_mul, Nat.succ_mul, Nat.add_mul]; omega] at hx'
    rw [flatMap_map]
    refine Perm.trans (Perm.of_eq (flatMap_congr ?_)) hx'
    intro q hq
    dsimp only [cat]
    rw [Path.xs_follow (meet q hq), Path.after_rename]
  · have hy : (ps.flatMap Path.ys).Perm (interval 0 (d * p)) := by
      rw [interval_zero]
      exact h.ys
    have gy : (ws.flatMap Path.ys).Perm (interval 0 (e * p)) := by
      rw [interval_zero]
      exact g.ys
    have hy' := join_resources (k := d * p) hn hy gy (by omega)
    rw [interval_zero, ← Nat.add_mul] at hy'
    simpa only [cat, shiftW, flatMap_map, Path.ys_follow, Path.ys_rename] using hy'
  · have hs := join_resources (k := 2 * (d * p)) (a := r) (b := r)
      (n := 2 * d * p) (m := 2 * e * p) hn h.sums g.sums (by rw [Nat.mul_assoc]; omega)
    rw [show 2 * d * p + 2 * e * p = 2 * (d + e) * p by
      rw [Nat.mul_add, Nat.add_mul]] at hs
    rw [flatMap_map]
    refine Perm.trans (Perm.of_eq (flatMap_congr ?_)) hs
    intro q hq
    dsimp only [cat]
    rw [Path.sums_follow (meet q hq), Path.sums_translate]
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hw
    rw [first q hq]
    exact action q hq


  · intro z hz
    obtain ⟨q,hq,hz⟩ := mem_flatMap.mp hz
    refine mem_flatMap.mpr ⟨cat q,mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    rw [show (cat q).edges = _ from Path.edges_follow (meet q hq)]
    exact mem_append_left _ hz
  · intro z hz
    obtain ⟨w,hw,hz⟩ := mem_flatMap.mp hz
    obtain ⟨q,hq,rfl⟩ := mem_map.mp (hn.symm.subset hw)
    refine mem_flatMap.mpr ⟨cat q,mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    rw [show (cat q).edges = _ from Path.edges_follow (meet q hq)]
    exact mem_append_right _ (by
      rw [show (shiftW q).edges = _ from Path.edges_rename _ _ _]
      exact mem_map.mpr ⟨_,hz,rfl⟩)

#print axioms Acts.compose_edges

/-- Send f i to g i, for all input indices i of a block. -/
theorem between_marks {p : ℕ} {f g : ℕ → ℕ}
    (hf : ((range p).map f).Perm (range p)) (hg : ((range p).map g).Perm (range p)) :
    ∃ γ : ℕ → ℕ, ((range p).map γ).Perm (range p) ∧ ∀ i, i < p → γ (f i) = g i := by
  let γ := fun j => if h : j ∈ (range p).map f then
    g (Classical.choose (mem_map.mp h)) else 0
  have he (i) (hi : i ∈ range p) : γ (f i) = g i := by
    have hm : f i ∈ (range p).map f := mem_map.mpr ⟨i,hi,rfl⟩
    obtain ⟨h₁,h₂⟩ := Classical.choose_spec (mem_map.mp hm)
    exact (dif_pos hm).trans (congrArg g (inj_on_of_nodup_map
      (hf.symm.nodup nodup_range) h₁ hi h₂))
  refine ⟨γ,?_,fun i hi => he i (mem_range.mpr hi)⟩
  refine (hf.symm.map γ).trans (Perm.trans (Perm.of_eq ?_) hg)
  rw [map_map]
  exact map_congr_left he

private theorem pair_perm (l : List ℕ) (f g : ℕ → ℕ) :
    (l.flatMap (fun i => [f i, g i])).Perm (l.map f ++ l.map g) := by
  have h := map_append_flatMap_perm l f (fun i => [g i])
  rw [← map_eq_flatMap] at h
  exact h.symm


/-- Both matchings are indexed by the new Y position. -/
theorem two_matchings {p r : ℕ} {f g : ℕ → ℕ} (hf : Admissible p r f)
    (hg : Admissible p r g) :
    ∃ ps γ, Acts p r 1 ps γ (fun _ => 2) ∧
      ∀ i < p, (f i,i) ∈ ps.flatMap Path.edges ∧ (p+g i,i) ∈ ps.flatMap Path.edges := by
  let step := fun i => Path.step (f i) i (.stop (p + g i))
  obtain ⟨γ,hγ,he⟩ := between_marks hf.perm hg.perm
  have he' : ((range p).map (fun i => p + g i)).Perm (interval p p) := by
    rw [show (fun i => p + g i) = (p + ·) ∘ g from rfl, ← map_map]
    exact hg.perm.map _
  refine ⟨(range p).map step,γ,⟨⟨?_,?_,?_,?_,?_⟩,hγ,?_⟩,?_⟩
  · rw [map_map]
    exact hf.perm
  · rw [map_map, Nat.one_mul]
    exact he'
  · rw [flatMap_map, show (1+1)*p = p+p by omega, range_add]
    exact (pair_perm (range p) f (fun i => p + g i)).trans (hf.perm.append he')
  · rw [flatMap_map,Nat.one_mul]
    change ((range p).flatMap (fun i => [id i])).Perm _
    rw [← map_eq_flatMap, map_id]
  · rw [flatMap_map, show 2*1*p = p+p by omega]
    have h := pair_perm (range p) (fun i => f i + i) (fun i => p + g i + i)
    have h₁ : ((range p).map (fun i => f i + i)).Perm (interval r p) := by
      simpa only [Nat.add_comm] using hf.sums
    have h₂ : ((range p).map (fun i => p + g i + i)).Perm (interval (r+p) p) := by
      simpa only [interval,map_map,Function.comp_def,Nat.add_assoc,Nat.add_left_comm,
        Nat.add_comm] using hg.sums.map (p + ·)
    exact h.trans ((h₁.append h₂).trans (Perm.of_eq (interval_join r p p)))
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hq
    simp [step,Path.last,Path.first,Path.edges,he i (mem_range.mp hi)]
  · intro i hi
    have hm : step i ∈ (range p).map step := mem_map.mpr ⟨i,mem_range.mpr hi,rfl⟩
    exact ⟨mem_flatMap.mpr ⟨_,hm,mem_cons_self ..⟩,
      mem_flatMap.mpr ⟨_,hm,mem_cons_of_mem _ (mem_cons_self ..)⟩⟩

#print axioms two_matchings

end Cut.Exchange
