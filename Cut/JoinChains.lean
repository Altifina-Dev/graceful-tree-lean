import Cut.JoinTour

/-!
Turning an itinerary into a walk with its exact length, labels, differences
and cut crossings. Each auxiliary path is directed from first to last,
and each bridge can be used in either direction.
-/

namespace Cut.Join

open List Exchange Packets

variable {p k n₁ n₂ N A B : ℕ} {u : Layout p N n₁ n₂ A B} {old₁ old₂ : List ℕ}
    {mate len : ℕ → ℕ} {f : ℕ → List Edge} {mid : ℕ → List ℕ}

def Layout.mark (u : Layout p N n₁ n₂ A B) (s : Bool) (x : ℕ) :=
  if s then u.inY x else u.outX x

def code (c : ℕ) (e : Edge) := (gap e,missed c e)

def codes (c : ℕ) (es : List Edge) := es.map (code c)

theorem code_reflect (c : ℕ) (es : List Edge) :
    (codes c (reflect es)).Perm (codes c es) := by
  simpa only [codes,reflect,map_map,Function.comp_def,code,gap_swap,missed_swap] using
    (List.reverse_perm es).map (code c)

theorem Walk.backwards {x y : ℕ} {es : List Edge} {ms : List ℕ} (h : Walk x y es)
    (hf : es.map Prod.fst = x :: ms) :
    (Join.reflect es).map Prod.fst = y :: ms.reverse := by
  unfold Walk at h
  rw [hf,cons_append,cons.injEq] at h
  simp only [Join.reflect,map_map,Function.comp_def,Prod.fst_swap,map_reverse,h.2,reverse_append,
    reverse_singleton,singleton_append]

def directed (f : ℕ → List Edge) (s : Bool) (x y : ℕ) :=
  if s then reflect (f y) else f x

def Paired (p : ℕ) (mate : ℕ → ℕ) (m : Meeting) := m.1 < p ∧ mate m.1 = m.2

structure Passage (u : Layout p N n₁ n₂ A B) (f : ℕ → List Edge) (mid : ℕ → List ℕ)
    (len : ℕ → ℕ) (s : Bool) (x y : ℕ) : Prop where
  walk : Walk (u.mark s x) (u.mark (!s) y) (directed f s x y)
  first : ((directed f s x y).map Prod.fst).Perm
    (u.mark s x :: mid (cross s x y).1)
  length : (directed f s x y).length + 2 * A =
    credit A B s + credit A B (!s) + len (cross s x y).1
  fees : (codes u.cut (directed f s x y)).Perm (codes u.cut (f (cross s x y).1))

theorem Bridges.passage (b : Bridges u old₁ old₂ mate len f mid)
    {s : Bool} {x y : ℕ} (h : Paired p mate (cross s x y)) :
    Passage u f mid len s x y := by
  cases s
  · have hx : x < p := h.1
    have he : mate x = y := h.2
    subst y
    refine ⟨b.walk x hx,Perm.of_eq (b.first x hx),?_,.rfl⟩
    simp [directed,cross,credit,b.length x hx]
    omega
  · have hy : y < p := h.1
    have he : mate y = x := h.2
    subst x
    refine ⟨(b.walk y hy).reflect,?_,?_,code_reflect _ _⟩
    · exact (Perm.of_eq ((b.walk y hy).backwards (b.first y hy))).trans
        ((List.reverse_perm _).cons _)
    · simp [directed,cross,credit,reflect,b.length y hy]
      omega

/-- An old path is looked up by side and the index of its first mark.
Its length field includes both end credits during the packet argument. -/
abbrev Paths := Bool → ℕ → List Edge

def piece (aux : Paths) (z : Stop) := aux z.1 z.2.first

def points (u : Layout p N n₁ n₂ A B) (aux : Paths) (z : Stop) :=
  (piece aux z).map Prod.fst ++ [u.mark z.1 z.2.last]

def Ready (u : Layout p N n₁ n₂ A B) (aux : Paths) (z : Stop) :=
  Walk (u.mark z.1 z.2.first) (u.mark z.1 z.2.last) (piece aux z) ∧
  (piece aux z).length + 2 * credit A B z.1 = z.2.value

structure Trip (u : Layout p N n₁ n₂ A B) (aux : Paths) (f : ℕ → List Edge)
    (mid : ℕ → List ℕ) (len : ℕ → ℕ)
    (s : Bool) (x : ℕ) (t : Bool) (y : ℕ) (ms : List Meeting) (zs : List Stop)
    (es : List Edge) : Prop where
  walk : Walk (u.mark s x) (u.mark t y) es
  first : (es.map Prod.fst).Perm
    ([u.mark s x] ++ zs.flatMap (points u aux) ++ ms.flatMap (fun m => mid m.1))
  length : es.length + ms.length * (2*A) =
    credit A B s + credit A B t + (zs.map (fun z => z.2.value)).sum +
    ((ms.map Prod.fst).map len).sum
  fees : (codes u.cut es).Perm
    (zs.flatMap (fun z => codes u.cut (piece aux z)) ++
      ms.flatMap (fun m => codes u.cut (f m.1)))

variable {aux : Paths} {s t : Bool} {x y : ℕ} {ms : List Meeting} {zs : List Stop}

theorem Itinerary.travel (it : Itinerary s x t y ms zs)
    (b : Bridges u old₁ old₂ mate len f mid) (hm : ∀ m ∈ ms, Paired p mate m)
    (hz : ∀ z ∈ zs, Ready u aux z) :
    ∃ es, Trip u aux f mid len s x t y ms zs es := by
  induction it with
  | direct s x y =>
    have ph := b.passage (s := s) (x := x) (y := y) (hm _ (mem_cons_self ..))
    refine ⟨directed f s x y,ph.walk,?_,?_,?_⟩
    · simpa only [flatMap_nil,flatMap_singleton,singleton_append,nil_append] using ph.first
    · simpa only [length_singleton,Nat.one_mul,map_nil,sum_nil,map_singleton,sum_singleton,
        Nat.add_zero] using ph.length
    · simpa only [flatMap_nil,flatMap_singleton,nil_append] using ph.fees
  | @next s t x z y ms zs it ih =>
    obtain ⟨hp,hr⟩ := forall_mem_cons.mp hm
    obtain ⟨⟨hw,hl⟩,hz'⟩ := forall_mem_cons.mp hz
    obtain ⟨es,h⟩ := ih hr hz'
    have ph := b.passage hp
    refine ⟨directed f s x z.first ++ piece aux (!s,z) ++ es,
      (ph.walk.append hw).append h.walk,?_,?_,?_⟩
    · rw [map_append,map_append]
      refine ((ph.first.append_right _).append h.first).trans ?_
      rw [perm_iff_count]
      intro n
      simp only [flatMap_cons,points,count_append,count_cons,count_nil]
      omega
    · have h₁ := ph.length
      have h₂ := h.length
      simp only [length_append,length_cons,Nat.succ_mul ms.length,map_cons,sum_cons]
      dsimp only at hl
      omega
    · unfold codes
      rw [map_append,map_append]
      refine ((ph.fees.append_right _).append h.fees).trans ?_
      rw [perm_iff_count]
      intro n
      simp only [flatMap_cons,codes,count_append]
      omega

#print axioms Itinerary.travel

def twig (stem : Paths) (x : Incidence) := stem x.inner x.mark

def anchored (u : Layout p N n₁ n₂ A B) (stem : Paths) (x : Incidence) (a : ℕ) :=
  Walk a (u.mark x.inner x.mark) (twig stem x) ∧ (twig stem x).length = x.value

def stemLabels (u : Layout p N n₁ n₂ A B) (stem : Paths) (c : Link) :=
  (twig stem c.left).map Prod.fst ++ [u.mark c.left.inner c.left.mark] ++
    (twig stem c.right).map Prod.snd

def stemEdges (stem : Paths) (c : Link) := twig stem c.left ++ twig stem c.right

def original (u : Layout p N n₁ n₂ A B) (aux : Paths) (z : Stop) :=
  Walk (u.mark z.1 z.2.first) (u.mark z.1 z.2.last) (piece aux z) ∧
  (piece aux z).length = z.2.value

def plus (A B : ℕ) (z : Stop) : Stop := (z.1,z.2.add (credit A B z.1))

theorem plus_tagged (A B : ℕ) (xs ys : List Aux) :
    (tagged false xs ++ tagged true ys).map (plus A B) =
      tagged false (xs.map (Aux.add (2*A))) ++ tagged true (ys.map (Aux.add (2*B+1))) := by
  simp only [map_append,tagged,map_map]
  rfl

theorem original.ready {z : Stop} (h : original u aux z) : Ready u aux (plus A B z) := by
  exact ⟨h.1, congrArg (· + 2 * credit A B z.1) h.2⟩

structure Segment (u : Layout p N n₁ n₂ A B) (stem aux : Paths)
    (f : ℕ → List Edge) (mid : ℕ → List ℕ)
    (a b : ℕ) (c : Link) (ms : List Meeting) (zs : List Stop) (es : List Edge) : Prop where
  walk : Walk a b es
  length : es.length = c.target
  first : (es.map Prod.fst).Perm
    (stemLabels u stem c ++ zs.flatMap (points u aux) ++ ms.flatMap (fun m => mid m.1))
  fees : (codes u.cut es).Perm
    (codes u.cut (stemEdges stem c) ++ zs.flatMap (fun z => codes u.cut (piece aux z)) ++
      ms.flatMap (fun m => codes u.cut (f m.1)))

variable {stem : Paths} {a b : ℕ} {c : Link} {q : Start} {rs : Packet}

theorem segment (br : Bridges u old₁ old₂ mate len f mid)
    (ha : anchored u stem c.left a) (hb : anchored u stem c.right b)
    (he : q.link = c.add A B) (hq : q.ok)
    (hm : ∀ m ∈ meetings q rs, Paired p mate m)
    (hz : ∀ z ∈ visits q rs, Ready u aux z)
    (hl : q.base + packetValue rs + (((meetings q rs).map Prod.fst).map len).sum =
      q.link.target + ((meetings q rs).map Prod.fst).length * (2*A)) :
    ∃ es, Segment u stem aux f mid a b c (meetings q rs) (visits q rs) es := by
  obtain ⟨es,trip⟩ := (itinerary q hq rs).travel br hm hz
  have hw := trip.walk
  have ht := trip.length
  have hs := trip.first
  rw [he] at hw hs
  rw [he,visits_value] at ht
  refine ⟨twig stem c.left ++ es ++ reflect (twig stem c.right),
    (ha.1.append hw).append hb.1.reflect,?_,?_,?_⟩
  · rw [length_append,length_append,reflect,length_map,length_reverse,ha.2,hb.2]
    rw [Start.base,he,length_map] at hl
    simp only [Link.base,Link.add,Incidence.add] at ht hl
    omega
  · rw [map_append,map_append]
    have hr : ((reflect (twig stem c.right)).map Prod.fst).Perm
        ((twig stem c.right).map Prod.snd) := by
      simpa only [reflect,map_map,Function.comp_def,Prod.fst_swap] using
        (List.reverse_perm (twig stem c.right)).map Prod.snd
    refine ((hs.append_left _).append hr).trans ?_
    rw [perm_iff_count]
    intro n
    simp only [stemLabels,Link.add,Incidence.add,count_append]
    omega
  · unfold codes
    rw [map_append,map_append]
    refine ((trip.fees.append_left _).append (code_reflect _ _)).trans ?_
    rw [perm_iff_count]
    intro n
    simp only [codes,stemEdges,map_append,count_append]
    omega

#print axioms segment

end Cut.Join
