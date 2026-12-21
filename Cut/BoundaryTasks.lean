import Cut.BoundaryClosed

/-!
One task for each unused input and each missing short length. The
boundary columns split into the requests, the closed entries and
the payments still due at high-output suppliers.
-/

namespace Cut.Boundary
open ScaleHigh List

def fromInput (w : Slot) : Task := if w.high then .highIn w.depth else .lowIn w.depth
def fromLow (w : Slot) : Task := .lowOut w.depth

def requests (ts : List Task) (b : Bool) :=
  (ts.filter (fun u => u.isInput == b)).map Task.endpoint

def jobs (us vs : List Slot) := us.map fromInput ++ vs.map fromLow

structure Filling (S : ℤ) (xs : List Slot) (ys ds : List ℤ) (rs : List Leaf)
    (ts : List Task) : Prop where
  large : Large S
  closed : Closed S xs ys ds
  leaf_even : ∀ l ∈ rs, l.slot.depth%2 = 0
  unique : ts.Nodup
  good : ∀ u ∈ ts, u.Good S
  count : (ts.length : ℤ) < 10*R S
  labels : (requests ts true ++ (xs.map (relative S) ++ rs.map (takeInput S))).Perm (inputs S)
  small : (requests ts false ++ ys.map short).Perm (lows S)
  big : (rs.map (takeOutput S) ++ ds.map (long S)).Perm (highs S)

variable {S k : ℤ} {w : Slot} {xs ss us vs : List Slot} {ys ds : List ℤ} {rs rows : List Leaf}
  {ts : List Task}

theorem fromInput_spec (w : Slot) :
    (fromInput w).isInput = true ∧ (fromInput w).endpoint = w := by
  obtain ⟨b,i⟩ := w
  cases b <;> exact ⟨rfl,rfl⟩

theorem fromLow_spec (b : w.high = false) :
    (fromLow w).isInput = false ∧ (fromLow w).endpoint = w := by
  cases w
  simpa [fromLow,Task.endpoint,Task.isInput] using b

theorem requests_inputs (us vs : List Slot) : requests (jobs us vs) true = us := by
  unfold requests jobs
  rw [filter_append,filter_eq_self.mpr,filter_eq_nil_iff.mpr,append_nil,map_map]
  · exact (map_congr_left (g := id) (fun w _ => (fromInput_spec w).2)).trans (map_id _)
  · intro u hu
    obtain ⟨w,_,rfl⟩ := mem_map.mp hu
    simp [fromLow,Task.isInput]
  · intro u hu
    obtain ⟨w,_,rfl⟩ := mem_map.mp hu
    simp [(fromInput_spec w).1]

theorem requests_outputs (us : List Slot) (lo : ∀ w ∈ vs, w.high = false) :
    requests (jobs us vs) false = vs := by
  unfold requests jobs
  rw [filter_append,filter_eq_nil_iff.mpr,filter_eq_self.mpr,nil_append,map_map]
  · exact (map_congr_left (g := id) (fun w hw => (fromLow_spec (lo w hw)).2)).trans (map_id _)
  · intro u hu
    obtain ⟨w,_,rfl⟩ := mem_map.mp hu
    rfl
  · intro u hu
    obtain ⟨w,_,rfl⟩ := mem_map.mp hu
    simp [(fromInput_spec w).1]

theorem jobs_unique (a : us.Nodup) (b : vs.Nodup) (lo : ∀ w ∈ vs, w.high = false) :
    (jobs us vs).Nodup := by
  refine nodup_append.mpr ⟨a.map_on ?_,b.map_on ?_,?_⟩
  · intro x _ y _ eq
    exact (fromInput_spec x).2.symm.trans ((congrArg Task.endpoint eq).trans (fromInput_spec y).2)
  · intro x hx y hy eq
    exact (fromLow_spec (lo x hx)).2.symm.trans ((congrArg Task.endpoint eq).trans
      (fromLow_spec (lo y hy)).2)
  · intro u hu v hv eq
    obtain ⟨x,_,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    have := (fromInput_spec x).1
    rw [eq,(fromLow_spec (lo y hy)).1] at this
    contradiction

theorem fill (p : Plan S ss rows) (c : Closed S xs ys ds) :
    ∃ ts, Filling S xs ys ds (cancel rows ds) ts := by
  let rs := cancel rows ds
  let ux := xs.map (relative S) ++ rs.map (takeInput S)
  let us := unused (inputs S) ux
  let vs := unused (lows S) (ys.map short)
  have nx := inputs_nodup S
  have ny : (lows S).Nodup := side_nodup ..
  have sub : rs <+ rows := cancel_sublist _ _
  have low (w : Slot) (hw : w ∈ vs) : w.high = false := (c.short_missing hw).1
  refine ⟨jobs us vs,p.large,c,fun _ hl => p.even (sub.subset hl),
    jobs_unique (nx.filter _) (ny.filter _) low,?_,?_,?_,?_,long_partition p c.realized⟩
  · intro u hu
    rcases mem_append.mp hu with left|right
    · obtain ⟨w,hw,rfl⟩ := mem_map.mp left
      have m := mem_inputs.mp (mem_unused.mp hw).1
      rwa [Task.Good,(fromInput_spec w).1,if_pos rfl,← Task.endpoint_depth,(fromInput_spec w).2]
    · obtain ⟨w,hw,rfl⟩ := mem_map.mp right
      exact (c.short_missing hw).2
  · have le : us.length ≤ (inputs S).length := length_filter_le _ _
    have le' : vs.length ≤ (lows S).length := length_filter_le _ _
    have := boundary_size p.large
    rw [jobs,length_append,length_map,length_map]
    omega
  · rw [requests_inputs]
    exact unused_partition nx (c.input_clean p sub) (c.input_sub p sub)
  · rw [requests_outputs _ low]
    exact unused_partition ny (c.ys_clean.map short_inj) c.short_sub

theorem Filling.lengths (f : Filling S xs ys ds rs ts) :
    ((requests ts false ++ ys.map short) ++
      (rs.map (takeOutput S) ++ ds.map (long S))).Perm (outputs S) :=
  f.small.append f.big

theorem Filling.apart (f : Filling S xs ys ds rs ts) {u : Task} (hu : u ∈ ts)
    (hi : u.isInput = true) : u.endpoint ∉ xs.map (relative S) := by
  have nd := f.labels.symm.nodup (inputs_nodup _)
  have mem : u.endpoint ∈ requests ts true :=
    mem_map_of_mem (mem_filter.mpr ⟨hu,by simp [hi]⟩)
  intro hit
  exact (nodup_append.mp nd).2.2 _ mem _ (mem_append.mpr (.inl hit)) rfl

theorem Filling.enough (f : Filling S xs ys ds rs ts) (a : Chosen k S)
    (hx : (xs.length : ℤ) ≤ 3*S) : (ts.length : ℤ) + xs.length < k := by
  have := a.tasks
  have := f.count
  omega

#print axioms fill
#print axioms Filling.apart
#print axioms Filling.enough

end Cut.Boundary
