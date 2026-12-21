import Cut.ScaleHighRuns

/-!
Windows for the provisional leaves. We retain separate bounds for
the initial suppliers and the later ones. Their union already
separates consecutive scales. Near S and T the sharper later bounds
leave the required gaps for the donors and the closure.
-/

namespace Cut.ScaleHigh

variable {S s t : ℤ} {l r : Leaf} {w : Slot}

namespace Run

theorem high_late (h : Run S s l) (big : cutoff ≤ s) (side : l.slot.high = false) :
    1690*s ≤ 1000*l.input.depth ∧ 1000*l.input.depth < 2692*s := by
  have b := (h.win big).low side
  have lo := h.lower
  have hi := h.upper
  simp only [top,side,Bool.false_eq_true,if_false] at lo hi
  simp only [Leaf.input]
  omega

theorem low_late (h : Run S s l) (big : cutoff ≤ s) (side : l.slot.high = true) :
    2806*s ≤ 1000*l.input.depth ∧ 1000*l.input.depth < 3808*s := by
  have b := (h.win big).high side
  have lo := h.lower
  have hi := h.upper
  simp only [top,side,if_true] at lo hi
  simp only [Leaf.input]
  omega

theorem high_early (h : Run S s l) (small : s < cutoff) (side : l.slot.high = false) :
    2*s ≤ l.input.depth ∧ l.input.depth < 3*s := by
  have e := h.early small
  have lo := h.lower
  have hi := h.upper
  simp only [top,side,Bool.false_eq_true,if_false] at e lo hi
  simp only [Leaf.input,e,zero]
  omega

theorem low_early (h : Run S s l) (small : s < cutoff) (side : l.slot.high = true) :
    3*s-2 ≤ l.input.depth ∧ l.input.depth < 4*s-2 := by
  have e := h.early small
  have lo := h.lower
  have hi := h.upper
  simp only [top,side,if_true] at e lo hi
  simp only [Leaf.input,e,one]
  omega

theorem high_leaf (h : Run S s l) (side : l.slot.high = false) :
    1690*s ≤ 1000*l.input.depth ∧ 1000*l.input.depth < 3000*s := by
  have := h.scale.pos
  rcases le_or_gt cutoff s with big|small
  · have := h.high_late big side
    omega
  · have := h.high_early small side
    omega

theorem low_leaf (h : Run S s l) (side : l.slot.high = true) :
    2806*s ≤ 1000*l.input.depth ∧ 1000*l.input.depth < 4000*s := by
  have := h.scale.pos
  rcases le_or_gt cutoff s with big|small
  · have := h.low_late big side
    omega
  · have := h.low_early small side
    omega

theorem beyond (h : Run S s l) : 2*first ≤ l.input.depth := by
  have := h.scale.lower
  cases e : l.slot.high
  · rcases le_or_gt cutoff s with big|small
    · have := h.high_late big e
      unfold cutoff radix at big
      unfold first
      omega
    · have := h.high_early small e
      omega
  · have := h.low_leaf e
    unfold first at *
    omega

theorem separate (h : Run S s l) (g : Run S t r)
    (side : l.slot.high = r.slot.high) (lt : s < t) : l.input.depth < r.input.depth := by
  have := h.scale.dyad.gap g.scale.dyad lt
  have := h.scale.pos
  cases e : r.slot.high
  · have := h.high_leaf (side.trans e)
    have := g.high_leaf e
    omega
  · have := h.low_leaf (side.trans e)
    have := g.low_leaf e
    omega

theorem inject (h : Run S s l) (g : Run S t r) (same : l.input = r.input) :
    l.deficit = r.deficit := by
  have side : l.slot.high = r.slot.high := by
    simpa [Leaf.input] using congrArg Slot.high same
  have eq := congrArg Slot.depth same
  rcases lt_trichotomy s t with e|e|e
  · have := h.separate g side e
    omega
  · subst t
    rcases lt_trichotomy l.deficit r.deficit with lt|eq|lt
    · have := h.strict g side lt
      omega
    · exact eq
    · have := g.strict h side.symm lt
      omega
  · have := g.separate h side.symm e
    omega

/-- Supplier slots lie in the gap between the leaf ranges at
scales t/16 and t/8. -/
theorem avoids (h : Run S s l) (a : Scale S t) (f : Window t w) : l.input ≠ w := by
  rintro rfl
  have side : l.input.high = !l.slot.high := rfl
  have := h.scale.pos
  have := h.scale.dyad.around a.dyad
  cases e : l.slot.high
  · have := h.high_leaf e
    have := f.high (by rw [side,e]; rfl)
    omega
  · have := h.low_leaf e
    have := f.low (by rw [side,e]; rfl)
    omega

theorem gap (h : Run S s l) (a : Large S) :
    1000*l.input.depth < 2692*S ∨ 2806*S ≤ 1000*l.input.depth := by
  have big := a.late
  have p := h.scale.pos
  rcases lt_trichotomy s S with e|e|e
  · have := h.scale.dyad.gap a.dyad e
    cases t : l.slot.high
    · have := h.high_leaf t
      omega
    · have := h.low_leaf t
      omega
  · subst s
    cases t : l.slot.high
    · exact .inl (h.high_late big t).2
    · exact .inr (h.low_leaf t).1
  · have := a.dyad.gap h.scale.dyad e
    cases t : l.slot.high
    · have := h.high_leaf t
      omega
    · have := h.low_leaf t
      omega

theorem high_top (h : Run S s l) (a : Large S) (side : l.slot.high = false) :
    1000*l.input.depth < 2692*T S ∧
    (1000*l.input.depth < 750*T S ∨ 845*T S ≤ 1000*l.input.depth) := by
  have p := h.scale.pos
  have bd := h.high_leaf side
  rcases h.scale.upper.eq_or_lt with e|e
  · have late : cutoff ≤ s := by
      have := a.late
      unfold T at e
      unfold cutoff radix at *
      omega
    have := h.high_late late side
    omega
  · have half := h.scale.dyad.gap a.top e
    rcases half.eq_or_lt with f|f
    · omega
    · have := h.scale.dyad.twice.gap a.top f
      omega

theorem top_limit (h : Run S s l) (a : Large S) (endDef : l.deficit ≤ 3*T S) :
    1000*l.input.depth ≤ 2808*T S := by
  have p := h.scale.pos
  have u := h.scale.upper
  cases side : l.slot.high
  · have := h.high_top a side
    omega
  · rcases u.eq_or_lt with e|e
    · have late : cutoff ≤ s := by
        have := a.late
        unfold T at e
        unfold cutoff radix at *
        omega
      have := (h.win late).high side
      simp only [Leaf.input]
      omega
    · have := h.scale.dyad.gap a.top e
      have := h.low_leaf side
      omega

end Run

theorem Initial.depth (h : Initial l) : l.input.depth = l.deficit := by
  simp [Leaf.input,h.2,zero]

theorem Valid.inject (h : Valid S l) (g : Valid S r) (same : l.input = r.input) :
    l.deficit = r.deficit := by
  have e := congrArg Slot.depth same
  rcases h.2 with i|⟨s,f⟩ <;> rcases g.2 with j|⟨t,z⟩
  · rw [← i.depth,← j.depth,e]
  · have := i.depth
    have := i.1
    have := z.beyond
    omega
  · have := j.depth
    have := j.1
    have := f.beyond
    omega
  · exact f.inject z same

theorem Valid.avoids (h : Valid S l) (offered : Offered S w) : l.input ≠ w := by
  rcases offered with rfl | ⟨t,i,sc,b,lo,hi,eq⟩
  · intro e
    have d : l.input.depth = 2 := congrArg Slot.depth e
    rcases h.2 with init|⟨s,f⟩
    · exact (mem_due.mp h.1).2.2 (init.depth.symm.trans d)
    · have := f.beyond
      unfold first at this
      omega
  have f : Window t w := eq.symm ▸ offer_window w.high b lo hi
  rcases h.2 with init|⟨s,g⟩
  · intro e
    have := congrArg Slot.depth e
    have := f.limits
    have := init.depth
    have u := init.1
    unfold first at u
    unfold cutoff radix at b
    omega
  · exact g.avoids sc f

#print axioms Valid.inject
#print axioms Valid.avoids
#print axioms Run.top_limit

end Cut.ScaleHigh
