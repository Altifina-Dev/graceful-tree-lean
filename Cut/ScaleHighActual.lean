import Cut.ScaleHighPlan
import Cut.ScaleHighUnits

/-!
Physical leaf payments. A supplier at an even half-depth is an
individual vertex. All entries of a triple use that same supplier.
The construction may later retain just a sublist of provisional rows.
-/

namespace Cut.ScaleHigh
open List

def Slot.twice (w : Slot) : Slot := ⟨w.high,2*w.depth⟩

def Leaf.expand (l : Leaf) : List Leaf :=
  (pack l.deficit).map (fun d => ⟨l.slot.twice,d⟩)

def Leaf.pay (P : ℤ) (l : Leaf) := |l.input.label P - l.slot.label P|

variable {S P : ℤ} {s t : Slot} {l r : Leaf} {rows rs : List Leaf} {ss : List Slot}

theorem Slot.twice_inj : s.twice = t.twice ↔ s = t := by
  cases s
  cases t
  simp [Slot.twice]

theorem Slot.back_twice (s : Slot) : s.twice.back = s := by
  cases s
  simp only [Slot.back,Slot.twice,Slot.mk.injEq,true_and,origin]
  split <;> omega

theorem Slot.twice_label (P : ℤ) (s : Slot) :
    s.twice.label (2*P) = 2*s.label P := by
  simp only [Slot.twice,Slot.label]
  split <;> omega

theorem Leaf.payment (le : l.deficit ≤ P) : l.pay P = P-l.deficit := by
  cases h : l.slot.high <;> simp [Leaf.pay,Leaf.input,Slot.label,h,abs_eq_max_neg] <;> omega

theorem Leaf.expand_mem :
    r ∈ l.expand ↔ r.slot = l.slot.twice ∧ r.deficit ∈ pack l.deficit := by
  cases r
  simp [Leaf.expand,eq_comm,and_comm]

theorem Leaf.expanded_deficits (l : Leaf) : l.expand.map Leaf.deficit = pack l.deficit := by
  simp [Leaf.expand,Function.comp_def]

theorem Leaf.expanded_inputs (even : l.slot.depth%2 = 0) :
    l.expand.map Leaf.input = l.input.expand := by
  have eq : (l.deficit-l.slot.depth)%2 = l.deficit%2 := by omega
  simp only [Leaf.expand,Slot.expand,Leaf.input,Slot.twice,pack,eq]
  split <;> simp [Leaf.input] <;> omega

theorem expanded_deficits (rs : List Leaf) :
    (rs.flatMap Leaf.expand).map Leaf.deficit = (rs.map Leaf.deficit).flatMap pack := by
  induction rs with
  | nil => rfl
  | cons l rs ih => simp only [flatMap_cons,map_append,map_cons,Leaf.expanded_deficits,ih]

theorem expanded_inputs (even : ∀ l ∈ rs, l.slot.depth%2 = 0) :
    (rs.flatMap Leaf.expand).map Leaf.input = (rs.map Leaf.input).flatMap Slot.expand := by
  induction rs with
  | nil => rfl
  | cons l rs ih =>
    rw [flatMap_cons,map_append,map_cons,flatMap_cons,
      Leaf.expanded_inputs (even l mem_cons_self),ih (fun r hr => even _ (mem_cons_of_mem l hr))]

theorem expanded_cost (rs : List Leaf) (w : Slot) :
    charge (rs.flatMap Leaf.expand) w.twice ≤ 3*charge rs w := by
  unfold charge
  induction rs with
  | nil => simp
  | cons l rs ih =>
    rw [flatMap_cons,filter_append,length_append,filter_cons]
    by_cases eq : l.slot = w
    · have le := length_filter_le (fun l : Leaf => l.slot == w.twice) l.expand
      have size := pack_size l.deficit
      rw [Leaf.expand,length_map] at le
      simp only [eq,beq_self_eq_true,↓reduceIte,length_cons]
      rw [Leaf.expand]
      omega
    · have empty : l.expand.filter (fun r => r.slot == w.twice) = [] := by
        apply filter_eq_nil_iff.mpr
        intro r hr
        simp [(Leaf.expand_mem.mp hr).1,Slot.twice_inj,eq]
      simpa [empty,eq] using ih

theorem Plan.even (h : Plan S ss rows) (hl : l ∈ rows) : l.slot.depth%2 = 0 := by
  rcases h.supplier l hl with e|e
  · rw [e]
    rfl
  · exact (h.clean _ e).even

theorem Plan.actual_inputs (h : Plan S ss rows) (sub : rs <+ rows) :
    (rs.flatMap Leaf.expand).map Leaf.input = (rs.map Leaf.input).flatMap Slot.expand :=
  expanded_inputs (fun _ hl => h.even (sub.subset hl))

theorem Plan.actual_labels (h : Plan S ss rows) (sub : rs <+ rows) :
    ((rs.flatMap Leaf.expand).map Leaf.input).Nodup := by
  rw [h.actual_inputs sub]
  exact nodup_expand ((sub.map _).nodup h.labels)

theorem Plan.actual_supplier (h : Plan S ss rows) (sub : rs <+ rows)
    (hl : l ∈ rs.flatMap Leaf.expand) : l.slot = zero ∨ l.slot ∈ ss.map Slot.twice := by
  obtain ⟨r,hr,hit⟩ := mem_flatMap.mp hl
  rw [(Leaf.expand_mem.mp hit).1]
  rcases h.supplier _ (sub.subset hr) with e|e
  · left
    rw [e]
    rfl
  · exact .inr (mem_map_of_mem e)

theorem Plan.actual_free (h : Plan S ss rows) (sub : rs <+ rows)
    (hl : l ∈ rs.flatMap Leaf.expand) :
    InputOK S l.input.back ∧ l.input.back ∉ ss := by
  have hit := mem_map_of_mem (f := Leaf.input) hl
  rw [h.actual_inputs sub,mem_expanded] at hit
  obtain ⟨r,hr,eq⟩ := mem_map.mp hit
  rw [← eq]
  exact ⟨h.bounds _ (sub.subset hr),h.free _ (sub.subset hr)⟩

theorem Plan.actual_cost (h : Plan S ss rows) (sub : rs <+ rows) (w : Slot) :
    (charge (rs.flatMap Leaf.expand) w.twice : ℤ) ≤ 3*allowance := by
  have bd := h.cost w
  have le : charge rs w ≤ charge rows w := (sub.filter _).length_le
  have := expanded_cost rs w
  omega

theorem Plan.actual_range (h : Plan S ss rows) (sub : rs <+ rows)
    (hl : l ∈ rs.flatMap Leaf.expand) :
    0 < l.input.depth ∧ l.input.depth < 6*T S ∧ 0 < l.deficit ∧ l.deficit ≤ 6*T S := by
  have bounds := (h.actual_free sub hl).1
  have lo := bounds.positive
  have hi := bounds.upper
  have big := h.large.big
  have : 2*l.input.back.depth-1 ≤ l.input.depth ∧ l.input.depth ≤ 2*l.input.back.depth+1 :=
    pack_range (mem_pack.mpr rfl)
  obtain ⟨r,hr,hit⟩ := mem_flatMap.mp hl
  obtain ⟨d,e,_⟩ := mem_due.mp (h.valid r (sub.subset hr)).1
  have eq := mem_pack.mp (Leaf.expand_mem.mp hit).2
  unfold origin at eq
  unfold T at *
  split at eq <;> omega

theorem Plan.actual_distinct (h : Plan S ss rows) (sub : rs <+ rows)
    (room : 12*T S ≤ P) :
    (((rs.flatMap Leaf.expand).map Leaf.input).map (Slot.label P)).Nodup := by
  have small (s : Slot) (hs : s ∈ (rs.flatMap Leaf.expand).map Leaf.input) : 2*s.depth < P := by
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hs
    have := (h.actual_range sub hl).2.1
    omega
  exact (h.actual_labels sub).map_on fun _ hs _ ht => Slot.label_inj (small _ hs) (small _ ht)

theorem Plan.actual_pay (h : Plan S ss rows) (sub : rs <+ rows)
    (room : 6*T S ≤ P) (hl : l ∈ rs.flatMap Leaf.expand) :
    l.pay P = P-l.deficit :=
  Leaf.payment ((h.actual_range sub hl).2.2.2.trans room)

#print axioms Plan.actual_cost
#print axioms Plan.actual_distinct
#print axioms Plan.actual_pay

end Cut.ScaleHigh
