import Cut.ExchangeLift

/-!
Extending a path cover across one layer in Section 6.

Both matches are indexed by the first X rank x. The common intermediate
rank is f x and the output is g x. The first list consists of the active
ends, the starts of new paths and the doubled positions. The second list
consists of the doubled positions and the other marks. A doubled input
must go to a mark. All ranks here are absolute nonnegative list indices.
-/

namespace Cut.Opening

open List Exchange

def tips (p : Path) := [p.first,p.last]

def roots (ps : List Path) (starts : List ℕ) := ps.flatMap tips ++ starts

/-- A row of the first matching is followed by the corresponding row of
the second. The last condition is enforced by the private marks. -/
structure Matches (src doubled finish ys low high : List ℕ) (f g : ℕ → ℕ) : Prop where
  via : ((src ++ doubled).map f).Perm ys
  out : ((src ++ doubled).map g).Perm (doubled ++ finish)
  first : ((src ++ doubled).map (fun i => i + f i)).Perm low
  second : ((src ++ doubled).map (fun i => g i + f i)).Perm high
  separate : ∀ i ∈ finish, i ∉ doubled
  privateMark : ∀ i ∈ doubled, g i ∉ doubled

section
variable (D : List ℕ) (f g : ℕ → ℕ)

/-- At most one extra pair of edges is needed after a doubled position. -/
def route (x : ℕ) : List ℕ := x :: (if g x ∈ D then [g x] else [])

def destination (x : ℕ) := if g x ∈ D then g (g x) else g x

def front (p : Path) :=
  let x := p.first
  let q := Path.step (g x) (f x) p
  if g x ∈ D then Path.step (g (g x)) (f (g x)) q else q

def back (p : Path) :=
  let x := p.last
  let q := p.extend (f x) (g x)
  if g x ∈ D then q.extend (f (g x)) (g (g x)) else q

def grow (p : Path) := back D f g (front D f g p)

def birth (x : ℕ) := back D f g (.stop x)

def layer (ps : List Path) (starts : List ℕ) :=
  ps.map (grow D f g) ++ starts.map (birth D f g)

@[simp] theorem front_first (p : Path) : (front D f g p).first = destination D g p.first := by
  unfold front destination
  dsimp only
  split <;> rfl

@[simp] theorem front_last (p : Path) : (front D f g p).last = p.last := by
  unfold front
  dsimp only
  split <;> rfl

@[simp] theorem back_last (p : Path) : (back D f g p).last = destination D g p.last := by
  unfold back destination
  dsimp only
  split <;> simp only [Path.last_extend]

@[simp] theorem back_first (p : Path) : (back D f g p).first = p.first := by
  unfold back
  dsimp only
  split <;> simp only [Path.first_extend]

theorem grow_length (p : Path) :
    (grow D f g p).edges.length = p.edges.length +
      (if g p.first ∈ D then 4 else 2) + (if g p.last ∈ D then 4 else 2) := by
  unfold grow back
  simp only [front_last]
  unfold front
  dsimp only
  split_ifs <;> simp [Path.edges_extend, Path.edges]

theorem birth_length (x : ℕ) :
    (birth D f g x).edges.length = if g x ∈ D then 4 else 2 := by
  unfold birth back
  simp only [Path.last]
  split <;> simp [Path.edges_extend, Path.edges]

theorem layer_tips (ps : List Path) (starts : List ℕ) :
    ((layer D f g ps starts).flatMap tips).Perm
      (starts ++ (roots ps starts).map (destination D g)) := by
  have h := map_append_flatMap_perm starts id (fun x => [destination D g x])
  simp only [map_id, ← map_eq_flatMap] at h
  simp only [layer, roots, flatMap_append, flatMap_map, map_append, map_flatMap,
    tips, grow, birth, back_first, front_first, back_last, front_last,
    map_cons, map_nil]
  exact (h.symm.append_left _).trans (perm_append_comm_assoc _ _ _)

end

namespace Matches

variable {src D finish ys low high : List ℕ} {f g : ℕ → ℕ}
    (h : Matches src D finish ys low high f g)

include h

theorem doubled_once :
    (src.flatMap (fun x => if g x ∈ D then [g x] else [])).Perm D := by
  let test := fun i : ℕ => decide (i ∈ D)
  have ht := h.out.filter test
  have ht₁ : (D.map g).filter test = [] := by
    apply filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    simpa [test] using h.privateMark x hx
  have ht₂ : D.filter test = D := filter_eq_self.mpr (fun x hx => by simp [test,hx])
  have ht₃ : finish.filter test = [] := filter_eq_nil_iff.mpr
    (fun x hx => by simpa [test] using h.separate x hx)
  rw [map_append, filter_append, filter_append, ht₁, ht₂, ht₃, append_nil, append_nil] at ht
  rw [map_eq_flatMap, filter_flatMap] at ht
  simpa [test, filter_cons] using ht

theorem route_perm : (src.flatMap (route D g)).Perm (src ++ D) := by
  have k := map_append_flatMap_perm src id (fun x => if g x ∈ D then [g x] else [])
  rw [map_id] at k
  exact k.symm.trans (h.doubled_once.append_left _)

/-- Removing one doubled output from each four-edge route leaves every
required final mark exactly once. -/
theorem destination_perm : (src.map (destination D g)).Perm finish := by
  have k := (h.route_perm.map g).trans h.out
  have eq (x : ℕ) : (route D g x).map g =
      (if g x ∈ D then [g x] else []) ++ [destination D g x] := by
    unfold route destination
    split <;> rfl
  rw [map_flatMap] at k
  simp only [eq] at k
  apply (perm_append_left_iff D).mp
  have h₁ := flatMap_append_perm src (fun x => if g x ∈ D then [g x] else [])
    (fun x => [destination D g x])
  rw [map_eq_flatMap]
  exact (h.doubled_once.symm.append_right _).trans (h₁.trans k)

end Matches

/-- The three inventories that are additive under path extension. -/
inductive Inventory where
  | X | Y | sums

def read : Inventory → Path → List ℕ
  | .X => Path.xs
  | .Y => Path.ys
  | .sums => Path.sums

def fee (f g : ℕ → ℕ) (x : ℕ) : Inventory → List ℕ
  | .X => [g x]
  | .Y => [f x]
  | .sums => [x + f x, g x + f x]

section
variable (D : List ℕ) (f g : ℕ → ℕ) (i : Inventory)

theorem front_read (p : Path) :
    (read i (front D f g p)).Perm
      (read i p ++ (route D g p.first).flatMap (fun x => fee f g x i)) := by
  unfold front route
  dsimp only
  cases i <;> split <;>
    simp only [read, fee, Path.xs, Path.ys, Path.sums_step, Path.first, flatMap_cons, flatMap_nil,
      append_nil, perm_iff_count] <;>
    intro n <;> simp only [count_cons, count_append, count_nil] <;> omega

theorem back_read (p : Path) :
    (read i (back D f g p)).Perm
      (read i p ++ (route D g p.last).flatMap (fun x => fee f g x i)) := by
  unfold back route
  dsimp only
  cases i <;> split <;>
    simp only [read, fee, Path.xs_extend, Path.ys_extend, Path.sums_extend,
      Path.last_extend, flatMap_cons, flatMap_nil, append_nil, append_assoc] <;> exact Perm.refl _

theorem grow_read (p : Path) :
    (read i (grow D f g p)).Perm
      (read i p ++ ((tips p).flatMap (route D g)).flatMap (fun x => fee f g x i)) := by
  have h := (back_read D f g i (front D f g p)).trans
    ((front_read D f g i p).append_right _)
  simpa only [grow, tips, front_last, flatMap_cons, flatMap_nil, append_nil, flatMap_append,
    append_assoc] using h

private theorem read_split {α : Type*} (ls : List α) (out : α → Path)
    (base : α → List ℕ) (inputs : α → List ℕ)
    (h : ∀ a, (read i (out a)).Perm
      (base a ++ ((inputs a).flatMap (route D g)).flatMap (fun x => fee f g x i))) :
    ((ls.map out).flatMap (read i)).Perm
      (ls.flatMap base ++ ((ls.flatMap inputs).flatMap (route D g)).flatMap
        (fun x => fee f g x i)) := by
  rw [flatMap_map]
  have k := flatMap_append_perm ls base
    (fun a => ((inputs a).flatMap (route D g)).flatMap (fun x => fee f g x i))
  have hs := (Perm.flatMap_left ls (fun a _ => h a)).trans k.symm
  simpa only [flatMap_assoc] using hs

theorem layer_read (ps : List Path) (starts : List ℕ) :
    ((layer D f g ps starts).flatMap (read i)).Perm
      (ps.flatMap (read i) ++ starts.flatMap (fun x => read i (.stop x)) ++
        ((roots ps starts).flatMap (route D g)).flatMap (fun x => fee f g x i)) := by
  have h := read_split D f g i ps (grow D f g) (read i) tips (grow_read D f g i)
  have k := read_split D f g i starts (birth D f g) (fun x => read i (.stop x)) (fun x => [x])
    (fun x => by rw [flatMap_singleton]; exact back_read D f g i (.stop x))
  rw [flatMap_singleton'] at k
  rw [layer, flatMap_append, roots, flatMap_append, flatMap_append]
  apply (h.append k).trans
  rw [perm_iff_count]
  intro n
  simp only [count_append]
  omega

end

/-- A cover records all positions and payments, including their multiplicities.
The two lists have independent ranks, so a common numeric rank is allowed. -/
structure Covers (ps : List Path) (xs ys sums marks : List ℕ) : Prop where
  x : (ps.flatMap Path.xs).Perm xs
  y : (ps.flatMap Path.ys).Perm ys
  pay : (ps.flatMap Path.sums).Perm sums
  marked : (ps.flatMap tips).Perm marks

namespace Covers

variable {ps qs : List Path} {xs ys sums marks xx yy zz mm : List ℕ}

theorem simple_disjoint (h : Covers ps xs ys sums marks)
    (hx : xs.Nodup) (hy : ys.Nodup) (hz : sums.Nodup) :
    (ps.flatMap Path.xs).Nodup ∧ (ps.flatMap Path.ys).Nodup ∧
    (ps.flatMap Path.sums).Nodup :=
  ⟨h.x.symm.nodup hx, h.y.symm.nodup hy, h.pay.symm.nodup hz⟩

theorem append (h : Covers ps xs ys sums marks) (k : Covers qs xx yy zz mm) :
    Covers (ps ++ qs) (xs ++ xx) (ys ++ yy) (sums ++ zz) (marks ++ mm) := by
  constructor
  · rw [flatMap_append]; exact h.x.append k.x
  · rw [flatMap_append]; exact h.y.append k.y
  · rw [flatMap_append]; exact h.pay.append k.pay
  · rw [flatMap_append]; exact h.marked.append k.marked

theorem empty : Covers [] [] [] [] [] :=
  ⟨Perm.refl _, Perm.refl _, Perm.refl _, Perm.refl _⟩

end Covers

namespace Matches

variable {src src' D finish ys low high : List ℕ} {f g : ℕ → ℕ}

theorem reindex (h : Matches src D finish ys low high f g) (hs : src'.Perm src) :
    Matches src' D finish ys low high f g := by
  have k := hs.append_right D
  exact ⟨(k.map f).trans h.via, (k.map g).trans h.out, (k.map _).trans h.first,
    (k.map _).trans h.second, h.separate, h.privateMark⟩

theorem fees (h : Matches src D finish ys low high f g) :
    let rs := (src.flatMap (route D g))
    (rs.flatMap (fun x => fee f g x .X)).Perm (D ++ finish) ∧
    (rs.flatMap (fun x => fee f g x .Y)).Perm ys ∧
    (rs.flatMap (fun x => fee f g x .sums)).Perm (low ++ high) := by
  intro rs
  refine ⟨?_, ?_, ?_⟩
  · simpa only [rs, fee, map_eq_flatMap] using (h.route_perm.map g).trans h.out
  · simpa only [rs, fee, map_eq_flatMap] using (h.route_perm.map f).trans h.via
  · have h₁ := (h.route_perm.map _).trans h.first
    have h₂ := (h.route_perm.map _).trans h.second
    have k := flatMap_append_perm rs (fun x => [x + f x]) (fun x => [g x + f x])
    simp only [← map_eq_flatMap, singleton_append] at k
    exact k.symm.trans (h₁.append h₂)

end Matches

/-- All active paths extend at both ends. New first-list marks give
additional paths. The two matching permutations suffice to prevent
cycles because a doubled input must be followed by a final mark. -/
theorem extend_cover {ps : List Path} {xs ys sums marks starts D finish y low high : List ℕ}
    {f g : ℕ → ℕ} (h : Covers ps xs ys sums marks)
    (hm : Matches (marks ++ starts) D finish y low high f g) :
    Covers (layer D f g ps starts) (xs ++ starts ++ (D ++ finish))
      (ys ++ y) (sums ++ (low ++ high)) (starts ++ finish) := by
  have m : Matches (roots ps starts) D finish y low high f g :=
    hm.reindex (h.marked.append_right starts)
  have nil : starts.flatMap (fun _ => ([] : List ℕ)) = [] :=
    flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  obtain ⟨hx,hy,hz⟩ := m.fees
  constructor
  · have k := layer_read D f g .X ps starts
    simp only [read, Path.xs, flatMap_singleton'] at k
    exact k.trans ((h.x.append_right _).append hx)
  · have k := layer_read D f g .Y ps starts
    simp only [read, Path.ys, nil, append_nil] at k
    exact k.trans (h.y.append hy)
  · have k := layer_read D f g .sums ps starts
    have he (x : ℕ) : (Path.stop x).sums = [] := rfl
    simp only [read, he, nil, append_nil] at k
    exact k.trans (h.pay.append hz)
  · exact (layer_tips D f g ps starts).trans (m.destination_perm.append_left _)

theorem layer_lengths (D : List ℕ) (f g : ℕ → ℕ) (ps : List Path) (starts : List ℕ)
    (p : Path) (hp : p ∈ layer D f g ps starts) :
    (∃ q ∈ ps, p = grow D f g q ∧
      q.edges.length+4 ≤ p.edges.length ∧ p.edges.length ≤ q.edges.length+8) ∨
    (∃ x ∈ starts, p = birth D f g x ∧ (p.edges.length = 2 ∨ p.edges.length = 4)) := by
  rcases mem_append.mp hp with h | h
  · obtain ⟨q,hq,rfl⟩ := mem_map.mp h
    exact .inl ⟨q, hq, rfl, by rw [grow_length]; split_ifs <;> omega⟩
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact .inr ⟨x, hx, rfl, by rw [birth_length]; split <;> omega⟩

/-- Merge two oriented paths through the single unused Y position y. -/
def merge (y : ℕ) (q : Path) : Path → Path
  | .stop x => .step x y q
  | .step x z p => .step x z (merge y q p)

section
variable (y : ℕ) (p q : Path)

@[simp] theorem merge_first : (merge y q p).first = p.first := by
  cases p <;> rfl

@[simp] theorem merge_last : (merge y q p).last = q.last := by
  induction p <;> simp [merge, Path.last, *]

theorem merge_xs : (merge y q p).xs = p.xs ++ q.xs := by
  induction p <;> simp [merge, Path.xs, *]

theorem merge_ys : (merge y q p).ys = p.ys ++ y :: q.ys := by
  induction p <;> simp [merge, Path.ys, *]

theorem merge_edges :
    (merge y q p).edges = p.edges ++ (p.last,y) :: (q.first,y) :: q.edges := by
  induction p with
  | stop => rfl
  | step a b t ih => simp only [merge, Path.edges, merge_first, ih, Path.last, cons_append]

theorem merge_sums :
    (merge y q p).sums = p.sums ++ (p.last+y) :: (q.first+y) :: q.sums := by
  simp only [Path.sums, merge_edges, map_append, map_cons]

theorem merge_length :
    (merge y q p).edges.length = p.edges.length + q.edges.length + 2 := by
  rw [merge_edges, length_append, length_cons, length_cons]
  omega

end

abbrev Pairing := Path × ℕ × Path

namespace Pairing

def pair (a : Pairing) := [a.1,a.2.2]
def splice (a : Pairing) := merge a.2.1 a.2.2 a.1
def remaining (a : Pairing) := [a.1.first,a.2.2.last]
def removed (a : Pairing) := [a.1.last,a.2.2.first]
def spent (a : Pairing) := [a.1.last+a.2.1, a.2.2.first+a.2.1]

theorem tips_split (ms : List Pairing) :
    ((ms.flatMap pair).flatMap tips).Perm (ms.flatMap remaining ++ ms.flatMap removed) := by
  rw [flatMap_assoc]
  refine Perm.trans ?_ (flatMap_append_perm ms remaining removed).symm
  apply Perm.flatMap_left
  intro a _
  rw [perm_iff_count]
  intro n
  simp [pair, tips, remaining, removed, count_cons]
  omega

theorem cover (ms : List Pairing) :
    Covers (ms.map splice)
      ((ms.flatMap pair).flatMap Path.xs)
      (((ms.flatMap pair).flatMap Path.ys) ++ ms.map (fun a => a.2.1))
      (((ms.flatMap pair).flatMap Path.sums) ++ ms.flatMap spent)
      (ms.flatMap remaining) := by
  constructor
  · simp [flatMap_map, splice, pair, flatMap_assoc, merge_xs]
  · rw [flatMap_map, flatMap_assoc, map_eq_flatMap]
    refine Perm.trans ?_ (flatMap_append_perm _ _ _).symm
    apply Perm.flatMap_left
    intro a _
    simp only [splice, pair, flatMap_cons, flatMap_nil, append_nil, merge_ys]
    rw [perm_iff_count]
    intro n
    simp [count_cons]
  · rw [flatMap_map, flatMap_assoc]
    refine Perm.trans ?_ (flatMap_append_perm _ _ _).symm
    apply Perm.flatMap_left
    intro a _
    simp only [splice, pair, flatMap_cons, flatMap_nil, append_nil, merge_sums]
    rw [perm_iff_count]
    intro n
    simp [spent, count_cons]
    omega
  · simp only [flatMap_map, splice, tips, merge_first, merge_last]
    exact Perm.refl _

end Pairing

theorem Covers.identity (ps : List Path) : Covers ps (ps.flatMap Path.xs)
    (ps.flatMap Path.ys) (ps.flatMap Path.sums) (ps.flatMap tips) :=
  ⟨Perm.refl _, Perm.refl _, Perm.refl _, Perm.refl _⟩

/-- The selected pairs are oriented so their used ends are the last and
first respectively. Resting paths are retained with both ends unchanged. -/
def update (rest active : List Path) (ms : List Pairing) (starts D : List ℕ)
    (f g : ℕ → ℕ) :=
  rest ++ layer D f g (active ++ ms.map Pairing.splice) starts

/-- One complete transition, including simultaneous disjoint mergers,
new paths and resting paths. Inputs specify the two matches and the choice
of mergers. Disjointness and simplicity follow whenever the resulting
inventories have no repeated entries, by Covers.simple_disjoint. -/
theorem adjacent {ps rest active : List Path} {ms : List Pairing}
    {xs ys sums marks starts D finish y low high : List ℕ} {f g : ℕ → ℕ}
    (h : Covers ps xs ys sums marks)
    (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (hm : Matches (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts)
      D finish y low high f g) :
    Covers (update rest active ms starts D f g)
      (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun a => a.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (low ++ high))
      (rest.flatMap tips ++ (starts ++ finish)) := by
  have work := (Covers.identity active).append (Pairing.cover ms)
  have out := (Covers.identity rest).append (extend_cover work hm)
  have hx := (hp.symm.flatMap_right Path.xs).trans h.x
  have hy := (hp.symm.flatMap_right Path.ys).trans h.y
  have hz := (hp.symm.flatMap_right Path.sums).trans h.pay
  simp only [flatMap_append] at hx hy hz
  refine ⟨out.x.trans ?_, out.y.trans ?_, out.pay.trans ?_, out.marked⟩
  · simpa only [append_assoc] using ((hx.append_right starts).append_right (D ++ finish))
  · simpa only [append_assoc] using
      ((hy.append_right (ms.map (fun a => a.2.1))).append_right y)
  · simpa only [append_assoc] using
      ((hz.append_right (ms.flatMap Pairing.spent)).append_right (low ++ high))

theorem update_count (rest active : List Path) (ms : List Pairing) (starts D : List ℕ)
    (f g : ℕ → ℕ) :
    (update rest active ms starts D f g).length + ms.length =
      (rest ++ (active ++ ms.flatMap Pairing.pair)).length + starts.length := by
  have h : (ms.flatMap Pairing.pair).length = 2*ms.length := by
    induction ms with
    | nil => rfl
    | cons a ms ih =>
      rw [flatMap_cons, length_append, ih, length_cons]
      have he : (Pairing.pair a).length = 2 := rfl
      omega
  simp only [update, layer, length_append, length_map, h]
  omega

theorem update_length {rest active : List Path} {ms : List Pairing} {L B : ℕ}
    (starts D : List ℕ) (f g : ℕ → ℕ)
    (hr : ∀ p ∈ rest, 0 < p.edges.length ∧ p.edges.length ≤ L)
    (ha : ∀ p ∈ active, p.edges.length ≤ L)
    (hm : ∀ a ∈ ms, a.1.edges.length ≤ B ∧ a.2.2.edges.length ≤ B)
    (p : Path) (hp : p ∈ update rest active ms starts D f g) :
    0 < p.edges.length ∧ p.edges.length ≤ max (L+8) (2*B+10) := by
  rcases mem_append.mp hp with h | h
  · have := hr _ h
    omega
  rcases layer_lengths _ _ _ _ _ _ h with ⟨q,hq,_,h₁,h₂⟩ | ⟨_,_,_,h⟩
  · rcases mem_append.mp hq with k | k
    · have := ha _ k
      omega
    · obtain ⟨a,hs,rfl⟩ := mem_map.mp k
      have := hm _ hs
      rw [Pairing.splice, merge_length] at h₂
      omega
  · omega

/-- Restoring the reserved positions uses no doubled rank, so each
resting path is lengthened by exactly four edges. -/
theorem restore {ps : List Path} {xs ys sums marks finish y low high : List ℕ}
    {f g : ℕ → ℕ} (h : Covers ps xs ys sums marks)
    (via : (marks.map f).Perm y) (out : (marks.map g).Perm finish)
    (left : (marks.map (fun i => i + f i)).Perm low)
    (right : (marks.map (fun i => g i + f i)).Perm high) :
    Covers (ps.map (grow [] f g)) (xs ++ finish) (ys ++ y) (sums ++ (low ++ high)) finish ∧
    ∀ p ∈ ps, (grow [] f g p).edges.length = p.edges.length + 4 := by
  have m : Matches (marks ++ []) [] finish y low high f g := by
    rw [append_nil]
    exact ⟨by simpa using via, by simpa using out, by simpa using left, by simpa using right,
      by simp, by simp⟩
  constructor
  · simpa [layer] using extend_cover h m
  · intro p _
    simp [grow_length]

#print axioms adjacent
#print axioms update_count
#print axioms update_length
#print axioms restore
#print axioms Pairing.cover
#print axioms extend_cover
#print axioms layer_lengths
#print axioms layer_read
#print axioms Matches.route_perm
#print axioms Matches.destination_perm

end Cut.Opening
