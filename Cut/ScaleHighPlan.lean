import Cut.ScaleHighBounds

/-!
List interface for all provisional payments. The usage bound counts
entries in half-units. It holds before canceling any payment and
includes the two suppliers at the beginning.
-/

namespace Cut.ScaleHigh
open List
open scoped Classical

variable {S s t : ℤ} {l r : Leaf} {w : Slot} {rows : List Leaf}

structure InputOK (S : ℤ) (x : Slot) : Prop where
  positive : 1 ≤ x.depth
  upper : 1000*x.depth ≤ 2808*T S
  clear : x ∉ path
  donor : ¬ Band S x.depth
  closure : x.high = true → ¬ Closure S x.depth

theorem Valid.input_ok (a : Large S) (h : Valid S l) : InputOK S l.input := by
  obtain ⟨lo,hi,miss⟩ := mem_due.mp h.1
  have large := a.big
  rcases h.2 with init | ⟨s,g⟩
  · have below := init.1
    unfold first at below
    have d := init.depth
    refine ⟨by omega,?_,?_,?_,?_⟩
    · unfold T
      omega
    · have h1 : l.input.high = true := by simp [Leaf.input,init.2,zero]
      simp only [path,zero,mem_cons,not_mem_nil,or_false]
      rintro (e|e|e) <;> rw [e] at h1 d <;> simp at h1 d
      omega
    · unfold Band
      omega
    · unfold Closure T
      omega
  · have beyond := g.beyond
    unfold first at beyond
    refine ⟨by omega,g.top_limit a hi,?_,?_,?_⟩
    · simp only [path,zero,mem_cons,not_mem_nil,or_false]
      rintro (e|e|e) <;> rw [e] at beyond <;> contradiction
    · have := g.gap a
      unfold Band
      omega
    · intro e
      have side : l.slot.high = false := by simpa [Leaf.input] using e
      have bd := g.high_top a side
      unfold Closure T at *
      omega

private theorem scale_of_large_slot (h : Valid S l) (large : 2 < l.slot.depth) :
    ∃ s, Run S s l ∧ cutoff ≤ s := by
  rcases h.2 with init|⟨s,rn⟩
  · rw [init.2] at large
    contradiction
  refine ⟨s,rn,?_⟩
  by_contra! e
  have := congrArg Slot.depth (rn.early e)
  split at this <;> simp [zero,one] at this <;> omega

theorem Valid.close (h : Valid S l) (g : Valid S r) (same : l.slot = r.slot) :
    r.deficit-l.deficit < 4*cutoff := by
  have pos := (mem_due.mp h.1).1
  by_cases small : r.deficit < 4*cutoff
  · omega
  have late : 2 < r.slot.depth := by
    rcases g.2 with init|⟨t,z⟩
    · have := init.1
      unfold cutoff radix at small
      unfold first at this
      omega
    · have := z.stages
      have := (z.win (by omega)).limits
      unfold cutoff radix at small
      omega
  obtain ⟨s,q,bs⟩ := scale_of_large_slot h (same ▸ late)
  obtain ⟨t,z,bt⟩ := scale_of_large_slot g late
  have win := q.win bs
  rw [same] at win
  have st := win.unique (z.win bt) q.scale z.scale
  subst t
  have := index_close bs (q.equal_index z bs same)
  unfold cutoff radix at *
  omega

def charge (rows : List Leaf) (w : Slot) := (rows.filter (fun l => l.slot == w)).length

def allowance : ℤ := 8*cutoff

theorem charge_bound (ok : ∀ l ∈ rows, Valid S l)
    (clean : (rows.map Leaf.deficit).Nodup) (w : Slot) :
    (charge rows w : ℤ) ≤ allowance := by
  let chosen := rows.filter (fun l => l.slot == w)
  change (chosen.length : ℤ) ≤ allowance
  by_cases empty : chosen = []
  · rw [empty,length_nil]
    decide
  obtain ⟨r,hr⟩ := exists_mem_of_ne_nil chosen empty
  have part (x : Leaf) (hx : x ∈ chosen) : x ∈ rows ∧ x.slot = w := by
    simpa [chosen] using hx
  have nd : (chosen.map Leaf.deficit).Nodup :=
    ((filter_sublist (l := rows) (p := fun l => l.slot == w)).map _).nodup clean
  have sub : chosen.map Leaf.deficit ⊆
      (Finset.Icc (r.deficit-4*cutoff) (r.deficit+4*cutoff-1)).toList := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
    have eq := (part x hx).2.trans (part r hr).2.symm
    have a := ok x (part x hx).1
    have b := ok r (part r hr).1
    have := a.close b eq
    have := b.close a eq.symm
    rw [Finset.mem_toList,Finset.mem_Icc]
    omega
  have le := (subperm_of_subset nd sub).length_le
  rw [length_map,Finset.length_toList,Int.card_Icc] at le
  unfold allowance
  unfold cutoff radix at *
  omega

structure Plan (S : ℤ) (ss : List Slot) (rs : List Leaf) : Prop where
  large : Large S
  unique : ss.Nodup
  positions : ∀ w, w ∈ ss ↔ Offered S w
  clean : ∀ w ∈ ss, SlotOK S w
  count : ∀ b : Bool, ((ss.filter (fun w => w.high == b)).length : ℤ) ≤ 2100*mu S
  valid : ∀ l ∈ rs, Valid S l
  supplier : ∀ l ∈ rs, l.slot = zero ∨ l.slot ∈ ss
  labels : (rs.map Leaf.input).Nodup
  bounds : ∀ l ∈ rs, InputOK S l.input
  free : ∀ l ∈ rs, l.input ∉ ss
  paid : (rs.map Leaf.deficit).Perm (due S).toList
  cost : ∀ w, (charge rs w : ℤ) ≤ allowance

variable {ss : List Slot}

theorem Plan.start (h : Plan S ss rows) : one ∈ ss :=
  (h.positions one).mpr (.inl rfl)

theorem Plan.offer (h : Plan S ss rows) {i : ℤ} (b : Bool)
    (sc : Scale S s) (late : cutoff ≤ s) (lo : 0 ≤ i) (hi : i < s/radix) :
    ScaleHigh.offer s b i ∈ ss :=
  (h.positions _).mpr (.inr ⟨s,i,sc,late,lo,hi,rfl⟩)

theorem Plan.size (h : Plan S ss rows) : (ss.length : ℤ) ≤ 4200*mu S := by
  have part := (filter_append_perm (fun w : Slot => w.high) ss).length_eq
  rw [length_append] at part
  have low := h.count false
  have high := h.count true
  rw [show (fun w : Slot => w.high == false) = (fun w => !w.high) by
    funext w; cases w.high <;> rfl] at low
  rw [show (fun w : Slot => w.high == true) = (fun w => w.high) by
    funext w; cases w.high <;> rfl] at high
  omega

theorem plan (a : Large S) : ∃ rows, Plan S (slots S) rows := by
  letI : Nonempty Leaf := ⟨⟨zero,1⟩⟩
  choose! f good using fun j (hj : j ∈ due S) => realize a hj
  let list := (due S).toList
  have due_mem (j : ℤ) (hj : j ∈ list) : j ∈ due S := Finset.mem_toList.mp hj
  have ok (l : Leaf) (hl : l ∈ list.map f) : Valid S l := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hl
    exact (good j (due_mem _ hj)).1
  have paid : ((list.map f).map Leaf.deficit).Perm list := by
    rw [map_map,map_congr_left (f := Leaf.deficit ∘ f) (g := id)
      (fun j hj => (good j (due_mem _ hj)).2),map_id]
  have nd : list.Nodup := Finset.nodup_toList _
  refine ⟨list.map f,a,slots_nodup _,fun _ => mem_slots a,fun _ h =>
    Offered.ok a ((mem_slots a).mp h),side_count a,ok,?_,?_,
    fun _ h => (ok _ h).input_ok a,?_,paid,charge_bound ok (paid.symm.nodup nd)⟩
  · intro l hl
    exact (ok l hl).use.imp_right ((mem_slots a).mpr)
  · rw [map_map]
    apply nd.map_on
    intro i hi j hj eq
    obtain ⟨u,v⟩ := good i (due_mem _ hi)
    obtain ⟨y,z⟩ := good j (due_mem _ hj)
    exact v.symm.trans ((u.inject y eq).trans z)
  · intro l hl hit
    exact (ok _ hl).avoids ((mem_slots a).mp hit) rfl

theorem construct {m : ℕ} (big : 90 ≤ m) :
    ∃ ss : List Slot, ∃ rows : List Leaf, Plan (2^m) ss rows :=
  ⟨_,plan (Large.of_exponent big)⟩

#print axioms construct
#print axioms Plan.size

end Cut.ScaleHigh
