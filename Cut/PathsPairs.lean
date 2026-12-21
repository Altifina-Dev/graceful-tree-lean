import Cut.LayerLength

/-!
Select short paths for the mergers by counting eligible endpoints.
The pairing may reverse paths, preserving all three inventories and
the two endpoints as unordered data.
-/

namespace Cut.Opening
open List Exchange

structure SameRows (ps qs : List Path) : Prop where
  x : (ps.flatMap Path.xs).Perm (qs.flatMap Path.xs)
  y : (ps.flatMap Path.ys).Perm (qs.flatMap Path.ys)
  z : (ps.flatMap Path.sums).Perm (qs.flatMap Path.sums)
  ends : (ps.flatMap tips).Perm (qs.flatMap tips)
  lengths : (ps.map (fun p => p.edges.length)).Perm (qs.map (fun p => p.edges.length))

namespace SameRows
variable {ps qs rs us : List Path}

theorem perm (h : ps.Perm qs) : SameRows ps qs :=
  ⟨h.flatMap_right _,h.flatMap_right _,h.flatMap_right _,h.flatMap_right _,h.map _⟩

theorem trans (h : SameRows ps qs) (k : SameRows qs rs) : SameRows ps rs :=
  ⟨h.x.trans k.x,h.y.trans k.y,h.z.trans k.z,h.ends.trans k.ends,h.lengths.trans k.lengths⟩

theorem append (h : SameRows ps qs) (k : SameRows rs us) : SameRows (ps ++ rs) (qs ++ us) := by
  constructor
  · rw [flatMap_append,flatMap_append]; exact h.x.append k.x
  · rw [flatMap_append,flatMap_append]; exact h.y.append k.y
  · rw [flatMap_append,flatMap_append]; exact h.z.append k.z
  · rw [flatMap_append,flatMap_append]; exact h.ends.append k.ends
  · rw [map_append,map_append]; exact h.lengths.append k.lengths

theorem cover {xs ys sums marks : List ℕ} (h : SameRows ps qs)
    (hc : Covers ps xs ys sums marks) : Covers qs xs ys sums marks :=
  ⟨h.x.symm.trans hc.x,h.y.symm.trans hc.y,h.z.symm.trans hc.pay,h.ends.symm.trans hc.marked⟩

theorem bound {B d : ℕ} (h : SameRows ps qs) (hb : Bounded B d ps) : Bounded B d qs := by
  intro q hq
  obtain ⟨p,hp,e⟩ := mem_map.mp (h.lengths.symm.subset (mem_map.mpr ⟨q,hq,rfl⟩))
  change p.edges.length = q.edges.length at e
  rw [← e]
  exact hb p hp

end SameRows

def turn : Path → Path
  | .stop x => .stop x
  | .step x y p => (turn p).extend y x

@[simp] theorem turn_first (p : Path) : (turn p).first = p.last := by
  induction p with
  | stop => rfl
  | step x y p ih => rw [turn, Path.first_extend, ih]; rfl

@[simp] theorem turn_last (p : Path) : (turn p).last = p.first := by
  cases p with
  | stop => rfl
  | step x y p => rw [turn, Path.last_extend]; rfl

@[simp] theorem turn_length (p : Path) : (turn p).edges.length = p.edges.length := by
  induction p with
  | stop => rfl
  | step x y p ih =>
    rw [turn, Path.edges_extend, length_append, ih, Path.edges]
    simp

theorem turn_rows (p : Path) : SameRows [p] [turn p] := by
  have hx : (turn p).xs = p.xs.reverse := by
    induction p with
    | stop => rfl
    | step x y p ih => rw [turn, Path.xs_extend, ih, Path.xs, reverse_cons]
  have hy : (turn p).ys = p.ys.reverse := by
    clear hx
    induction p with
    | stop => rfl
    | step x y p ih => rw [turn, Path.ys_extend, ih, Path.ys, reverse_cons]
  have hz : (turn p).sums = p.sums.reverse := by
    clear hx hy
    induction p with
    | stop => rfl
    | step x y p ih =>
      rw [turn, Path.sums_extend, turn_last, ih, Path.sums_step, reverse_append]
      rfl
  constructor
  · rw [flatMap_singleton,flatMap_singleton,hx]; exact (reverse_perm _).symm
  · rw [flatMap_singleton,flatMap_singleton,hy]; exact (reverse_perm _).symm
  · rw [flatMap_singleton,flatMap_singleton,hz]; exact (reverse_perm _).symm
  · simp only [flatMap_singleton,tips,turn_first,turn_last]
    exact Perm.swap _ _ _
  · simp

def goodPath (B : ℕ) (test : ℕ → Bool) (p : Path) :=
  decide (p.edges.length ≤ B) && (test p.first || test p.last)

def longPath (B : ℕ) (p : Path) := decide (B < p.edges.length)

theorem good_count (B : ℕ) (test : ℕ → Bool) (ps : List Path) :
    ((ps.flatMap tips).filter test).length ≤
      2*(ps.filter (goodPath B test)).length + 2*(ps.filter (longPath B)).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [flatMap_cons,filter_append,length_append,filter_cons,filter_cons]
    have h : ((tips p).filter test).length ≤ 2 := length_filter_le _ _
    by_cases h₁ : goodPath B test p
    · rw [if_pos h₁]
      split <;> simp only [length_cons] <;> omega
    · rw [if_neg h₁]
      split
      · rw [length_cons]; omega
      · rename_i h₂
        have h₃ : p.edges.length ≤ B := by simpa [longPath] using h₂
        simp [goodPath,h₃] at h₁
        simp only [tips,filter_cons,h₁.1,h₁.2,Bool.false_eq_true,if_false,filter_nil,
          length_nil]
        omega

abbrev Couple := Path × Path

def unpair (a : Couple) := [a.1,a.2]

def Suitable (B : ℕ) (test : ℕ → Bool) (a : Couple) :=
  a.1.edges.length ≤ B ∧ a.2.edges.length ≤ B ∧ test a.1.last ∧ test a.2.first

private theorem orient_pair {B : ℕ} {test : ℕ → Bool} {p q : Path}
    (hp : goodPath B test p) (hq : goodPath B test q) :
    ∃ a : Couple, Suitable B test a ∧ SameRows [p,q] (unpair a) := by
  simp only [goodPath, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hp hq
  obtain ⟨hp,ha | ha⟩ := hp <;> obtain ⟨hq,hb | hb⟩ := hq
  · exact ⟨(turn p,q),⟨by simpa, hq,by simpa, hb⟩,
      (turn_rows p).append (SameRows.perm (Perm.refl [q]))⟩
  · exact ⟨(turn p,turn q),⟨by simpa,by simpa,by simpa,by simpa⟩,
      (turn_rows p).append (turn_rows q)⟩
  · exact ⟨(p,q),⟨hp,hq,ha,hb⟩,SameRows.perm (Perm.refl _)⟩
  · exact ⟨(p,turn q),⟨hp,by simpa,ha,by simpa⟩,
      (SameRows.perm (Perm.refl [p])).append (turn_rows q)⟩

private theorem paired {B k : ℕ} {test : ℕ → Bool} (ps : List Path)
    (hl : ps.length = 2*k) (hg : ∀ p ∈ ps, goodPath B test p) :
    ∃ pairs : List Couple, pairs.length = k ∧ (∀ a ∈ pairs, Suitable B test a) ∧
      SameRows ps (pairs.flatMap unpair) := by
  induction k generalizing ps with
  | zero =>
    have : ps = [] := by simpa using hl
    subst ps
    exact ⟨[],rfl,by simp,SameRows.perm (Perm.refl _)⟩
  | succ k ih =>
    match ps with
    | [] => simp at hl
    | [_] => simp only [length_cons, length_nil] at hl; omega
    | p :: q :: ps =>
      simp only [length_cons] at hl
      obtain ⟨pairs,n,hg',he⟩ := ih ps (by omega)
        (fun _ hx => hg _ (mem_cons_of_mem _ (mem_cons_of_mem _ hx)))
      obtain ⟨a,ha,hr⟩ := orient_pair (hg p (by simp)) (hg q (by simp))
      refine ⟨a :: pairs, by rw [length_cons,n], ?_, hr.append he⟩
      intro b hb
      rcases mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hg' _ hb

/-- Select k disjoint pairs, orienting their chosen ends towards one
another. The remaining paths are drawn without reversal from ps. -/
theorem select_pairs {B k : ℕ} (test : ℕ → Bool) (ps : List Path)
    (enough : 4*k+2*(ps.filter (longPath B)).length ≤
      ((ps.flatMap tips).filter test).length) :
    ∃ (rest : List Path) (pairs : List Couple), rest ⊆ ps ∧ pairs.length = k ∧
      (∀ a ∈ pairs, Suitable B test a) ∧ SameRows ps (rest ++ pairs.flatMap unpair) := by
  let good := ps.filter (goodPath B test)
  let other := ps.filter (fun p => !(goodPath B test p))
  have hg : 2*k ≤ good.length := by
    have := good_count B test ps
    unfold good
    omega
  obtain ⟨pairs,n,hs,he⟩ := paired (B := B) (test := test) (k := k) (good.take (2*k))
    (by rw [length_take,min_eq_left hg]) (fun _ hx => (mem_filter.mp (mem_of_mem_take hx)).2)
  let rest := good.drop (2*k) ++ other
  have split : ps.Perm (rest ++ good.take (2*k)) := by
    refine (filter_append_perm (goodPath B test) ps).symm.trans ?_
    change (good ++ other).Perm _
    unfold rest
    refine Perm.trans ?_ perm_append_comm
    rw [← append_assoc, take_append_drop]
  refine ⟨rest,pairs,?_,n,hs,(SameRows.perm split).trans
    ((SameRows.perm (Perm.refl rest)).append he)⟩
  exact fun _ hx => split.symm.subset (mem_append_left _ hx)

def inBand (t r x : ℕ) := decide (t+3*r ≤ x ∧ x ≤ t+5*r)

def vias (ms : List Pairing) := ms.map (fun a => a.2.1)

/-- The only required counts are the supply of eligible ends and the
omissions in the Y and payment bands. Neither the pairs nor their
intermediate ranks are prescribed in advance. -/
theorem prepare_mergers {B k t r : ℕ} (ps : List Path) (ys sums : List ℕ)
    (hd : (ps.flatMap tips).Nodup)
    (enough : 4*k+2*(ps.filter (longPath B)).length ≤
      ((ps.flatMap tips).filter (inBand t r)).length)
    (room : 5*k + holes ys (t+10*r) (t+12*r) +
      2*holes sums (2*t+13*r) (2*t+17*r) ≤ 2*r+1) :
    ∃ (rest : List Path) (ms : List Pairing), rest ⊆ ps ∧ ms.length = k ∧
      (∀ a ∈ ms, a.1.edges.length ≤ B ∧ a.2.2.edges.length ≤ B) ∧
      SameRows ps (rest ++ ms.flatMap Pairing.pair) ∧
      (vias ms).Nodup ∧ vias ms ⊆ ys ∧
      (ms.flatMap Pairing.spent).Nodup ∧ ms.flatMap Pairing.spent ⊆ sums := by
  obtain ⟨rest,pairs,hr,hn,hs,he⟩ := select_pairs _ _ enough
  have ht := he.ends.nodup hd
  rw [flatMap_append, flatMap_assoc] at ht
  have distinct (a : Couple) (ha : a ∈ pairs) : a.1.last ≠ a.2.first := by
    have d := (nodup_flatMap.mp ht.of_append_right).1 _ ha
    rw [unpair, flatMap_cons, flatMap_singleton] at d
    intro eq
    exact disjoint_of_nodup_append d (show a.1.last ∈ tips a.1 by simp [tips])
      (show a.1.last ∈ tips a.2 by simp [tips,eq])
  have ends (a : Couple) (ha : a ∈ pairs) :
      t+3*r ≤ a.1.last ∧ a.1.last ≤ t+5*r ∧ t+3*r ≤ a.2.first ∧ a.2.first ≤ t+5*r := by
    obtain ⟨_,_,u,v⟩ := hs a ha
    simp only [inBand,decide_eq_true_eq] at u v
    exact ⟨u.1,u.2,v⟩
  obtain ⟨ms,hms,hv,hz,hmenu⟩ := merge_band (Y := ys.toFinset) (S := sums.toFinset)
    ends distinct (by rw [hn]; exact room)
  have size := congrArg List.length hms
  rw [length_map,hn] at size
  have code : ms.flatMap Pairing.pair = pairs.flatMap unpair := by
    rw [← hms,flatMap_map]
    rfl
  refine ⟨rest,ms,hr,size,?_,by rw [code]; exact he,hv,?_,hz,?_⟩
  · intro a ha
    have hmem : (a.1,a.2.2) ∈ pairs := by rw [← hms]; exact mem_map.mpr ⟨a,ha,rfl⟩
    exact ⟨(hs _ hmem).1,(hs _ hmem).2.1⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
    exact mem_toFinset.mp (Finset.mem_filter.mp (hmenu a ha)).1
  · intro z hz'
    obtain ⟨a,ha,he'⟩ := mem_flatMap.mp hz'
    obtain ⟨_,u,v⟩ := Finset.mem_filter.mp (hmenu a ha)
    rw [Pairing.spent,mem_cons,mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact mem_toFinset.mp u
    · exact mem_toFinset.mp v

#print axioms prepare_mergers
#print axioms select_pairs

end Cut.Opening
