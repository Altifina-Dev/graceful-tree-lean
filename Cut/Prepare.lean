import Cut.PrepareOmissions

/-!
Direct openings, including the inner opening. Provided the numerical
cutoffs satisfy spacing, width and local count estimates, no geometric
branch of the path construction is an additional hypothesis. The
tests on the cutoffs refer only to the prescribed part.
-/

namespace Cut.Opening.Prepare
open List Exchange

def measured (px py : List ℕ) (es : List Edge) (t : ℕ) : ℤ :=
  t - 2*(capped t px+capped t py) + capped (2*t) (es.map Edge.payment)

variable {U V p k B D N d l s : ℕ} {Δ : ℤ} {G : Goal} {px py pm : List ℕ}
    {es : List Edge} {i last : Cutoff} {js : List Cutoff}

theorem measured_eq (part : Partition U V p k G.x G.y G.sums G.marks px py pm es)
    {t : ℕ} (hx : t ≤ U) (hy : t ≤ V) (hz : 2*t ≤ U+V-k) :
    measured px py es t = widthAt t G.x G.y G.sums := by
  have he := complete_width hx hy hz
  unfold widthAt capped at he
  rw [← (part.xRanks.map _).sum_eq,← (part.yRanks.map _).sum_eq,
    ← (part.paid.map _).sum_eq] at he
  simp only [map_append,sum_append] at he
  unfold measured widthAt capped
  omega

/-- Only the scalar coordinates of the cutoffs enter the gap test. -/
def scalar (i : Cutoff) : Site := i.site ⟨[],[],[],[]⟩

theorem Gap.on_lists {j : Cutoff} {r q : ℕ} (h : Gap B D N r q (scalar i) (scalar j))
    (G : Goal) : Gap B D N r q (i.site G) (j.site G) :=
  ⟨h.denom,h.large,h.width,h.room,h.pos,h.sparse,h.scale,h.low,h.high,h.merge,h.start,
    h.here,h.there,h.move,h.count,h.nextLow,h.nextHigh⟩

/-- The nonterminal checks are at the given width and rank cutoffs.
There is one direct step after the last such cutoff. -/
def Checks (B D N U V k : ℕ) (px py : List ℕ) (es : List Edge)
    (last : Cutoff) : List Cutoff → Cutoff → Prop
  | [], i => Counts U V k px py es last ∧ ∃ r q, Gap B D N r q (scalar i) (scalar last)
  | j :: js, i => Counts U V k px py es j ∧ j.t ≤ U ∧ j.t ≤ V ∧ 2*j.t ≤ U+V-k ∧
      (∃ n c, Scale (measured px py es j.t) j.w n j.a c j.e j.t 0 ∧ j.l+c = j.w) ∧
      (∃ r q, Gap B D N r q (scalar i) (scalar j) ∧ 20*j.a ≤ q ∧ 8*r ≤ j.a) ∧
      Checks B D N U V k px py es last js j

theorem Checks.grid (h : Checks B D N U V k px py es last js i)
    (part : Partition U V p k G.x G.y G.sums G.marks px py pm es)
    (sorted : Sorted G) (top : Top U V p k Δ last s px py pm es) : Grid B D N G last js i := by
  induction js generalizing i with
  | nil =>
    rw [Checks] at h
    obtain ⟨loc,r,q,gap⟩ := h
    rw [Grid]
    exact ⟨top.finish part sorted (loc.localBounds part),r,q,gap.on_lists G⟩
  | cons j js ih =>
    rw [Checks] at h
    obtain ⟨loc,hx,hy,hz,sc,⟨r,q,gap,small,large⟩,next⟩ := h
    rw [measured_eq part hx hy hz] at sc
    rw [Grid]
    exact ⟨loc.localBounds part,sc,⟨r,q,gap.on_lists G,small,large⟩,ih next⟩

theorem Checks.geometry (h : Checks B D N U V k px py es last js (first d l))
    (part : Partition U V p k G.x G.y G.sums G.marks px py pm es)
    (sorted : Sorted G) (top : Top U V p k Δ last s px py pm es)
    (low : Bottom U V k d l px py es) (hl : 2 ≤ l) :
    Geometry B D N G true (js.map (fun _ => true)) (squareStart d l) := by
  have st := low.start part
  have init := st.localBounds sorted hl
  have hg := simple part
  have path := (h.grid part sorted top).track hg sorted init
  have out := path.geometry hg (init.ranks hg sorted) (st.state sorted hl)
  simpa only [map_map,Function.comp_def] using out

theorem large_denom (oracle : IntervalPrinciple) :
    ∃ D N : ℕ, 4 ≤ D ∧ ∀ n, N ≤ n → MatchCentered n (n/D) := by
  obtain ⟨D,N,hD,matchIt⟩ := oracle
  refine ⟨D+4,N,by omega,?_⟩
  intro n hn x y z hx hy hz hxy hxz hlen hs
  have he : n/(D+4) ≤ n/D := Nat.div_le_div_left (by omega : D ≤ D+4) hD
  exact matchIt n hn x y z hx hy hz hxy hxz (by omega) hs

theorem all_direct (cs : List Cutoff) :
    directCount (cs.map (fun _ => true)) = cs.length := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    rw [map_cons,directCount,ih,length_cons]
    exact Nat.add_comm _ _

/-- Complete a direct opening from its prescribed ranks, free sorted
lists and scalar cutoffs. Every free path has positive length and at
most 2B+14+8L edges for L strips. -/
theorem direct_cover (oracle : IntervalPrinciple) :
    ∃ D N : ℕ, 4 ≤ D ∧ ∀ {U V p k B d l s : ℕ} {Δ : ℤ} {G : Goal} {px py pm : List ℕ}
      {es : List Edge} {last : Cutoff} {js : List Cutoff},
      2 ≤ l → 4*l-2 ≤ B → Sorted G →
      Partition U V p k G.x G.y G.sums G.marks px py pm es →
      Top U V p k Δ last s px py pm es → Bottom U V k d l px py es →
      2*(weight px py pm es + (es.map Edge.correction).sum) =
        2*(k : ℤ)*(k-1 : ℤ)+Δ*(Δ-1) →
      Checks B D N U V k px py es last js (first d l) →
      ∃ ps : List Path, (ps.flatMap Path.xs ++ px).Perm (range U) ∧
        (ps.flatMap Path.ys ++ py).Perm (range V) ∧
        (ps.flatMap Path.sums ++ es.map Edge.payment).Perm (range (U+V-k)) ∧
        (ps.flatMap tips ++ pm).Perm (interval (U-p) p) ∧
        ps.length+s = k ∧
        ∀ q ∈ ps, 0 < q.edges.length ∧ q.edges.length ≤ 2*B+14+8*(js.length+1) := by
  obtain ⟨D,N,hD,matchIt⟩ := large_denom oracle
  refine ⟨D,N,hD,?_⟩
  intro U V p k B d l s Δ G px py pm es last js hl hb sorted part top low eq checks
  have ht := (final_moment top.pos top.count top.room top.total part).mpr eq
  have plan := (checks.geometry part sorted top low hl).plan
  obtain ⟨ps,hc,len⟩ := plan.cover matchIt ht (start (by omega) hb)
  obtain ⟨hx,hy,hz,hm,hn⟩ := part.complete hc
  have := top.count
  have := top.marks
  have := top.pos
  exact ⟨ps,hx,hy,hz,hm,by omega,by simpa only [all_direct,zero_add,Bool.toNat_true] using len⟩

#print axioms Checks.geometry
#print axioms direct_cover

end Cut.Opening.Prepare
