import Cut.MixRepairError

/-!
While adjusting signs a removed row keeps all its label entries.
Its signed lengths may be reassigned, provided their magnitudes
are preserved. This makes its contribution to each error explicit.
-/

namespace Cut.MixRepair
open Rotation List

def signedValue (M : ℤ) (f : Pot) (e : Edge) := signedCenter M e+read e f
def editAt (path : Bool) (M : ℤ) (f : Pot) (g : Edge → ℤ) (e : Edge) :=
  if e ∈ lengths path then g e-signedCenter M e else read e f

def edited (path : Bool) (M : ℤ) (f : Pot) (g : Edge → ℤ) :=
  (edges path).map (fun e => (e,editAt path M f g e))

structure Added (path : Bool) (M : ℤ) (owner : Port → Pot) (taken js : List Port) : Prop where
  counts : EqualCounts path js
  size : js.length ≤ 6*taken.length
  good : ∀ z ∈ js, Good path M z
  assets : (js.map (actual path M)).Perm
    ((contents path (taken.map owner)).map (actual path M))

variable {path : Bool} {M : ℤ} {owner : Port → Pot} {us vs js ks : List Port}
  {e : Edge} {f : Pot} {g : Edge → ℤ}

theorem Added.empty (path : Bool) (M : ℤ) (owner : Port → Pot) :
    Added path M owner [] [] :=
  ⟨⟨0,fun _ _ => rfl⟩,le_rfl,by simp,Perm.refl _⟩

theorem Added.append (a : Added path M owner us js) (b : Added path M owner vs ks) :
    Added path M owner (us ++ vs) (js ++ ks) := by
  refine ⟨a.counts.append b.counts,?_,forall_mem_append.mpr ⟨a.good,b.good⟩,?_⟩
  · rw [length_append,length_append]
    have := a.size
    have := b.size
    omega
  · rw [map_append,map_append,contents_append,map_append]
    exact a.assets.append b.assets

theorem edit_read (M : ℤ) (f : Pot) (g : Edge → ℤ) (he : e ∈ edges path) :
    extract e (edited path M f g) = [editAt path M f g e] := by
  let xs : Orders := fun d => [editAt path M f g d]
  have entry : edited path M f g = collect (edges path) xs := by
    simp [edited,collect,xs,tagged,← map_eq_flatMap]
  rw [entry,extract_collect (edges_nodup path),if_pos he]

theorem edit_counts (path : Bool) (M : ℤ) (f : Pot) (g : Edge → ℤ) :
    EqualCounts path (edited path M f g) :=
  ⟨1,fun _ he => by rw [number,edit_read _ _ _ he]; rfl⟩

theorem edit_error (M : ℤ) (f : Pot) (g : Edge → ℤ) (he : e ∈ lengths path) :
    err path (edited path M f g) e = g e-signedValue M f e := by
  have fixed (d : Edge) (m : d ∈ edges path) (no : d ∉ lengths path) :
      amount (edited path M f g) d = amount (ports path f) d := by
    rw [(read_row _ _ m).1,amount,edit_read _ _ _ m,sum_singleton,editAt,if_neg no]
  have total : read e (totalsFrom path (edited path M f g)) =
      read e (totalsFrom path (ports path f)) := by
    cases path
    · simp [lengths] at he
      subst e
      simp only [Rotation.read,first,col,totalsFrom,Bool.false_eq_true,if_false,
        fixed anchorEdge (by decide) (by decide),fixed leafEdge (by decide) (by decide)]
    · simp [lengths] at he
      rcases he with rfl|rfl|rfl <;>
        simp only [Rotation.read,first,middle,last,col,totalsFrom,if_true,
          fixed anchorEdge (by decide) (by decide),fixed xEdge (by decide) (by decide),
          fixed yEdge (by decide) (by decide)]
  have row := err_row path f he
  rw [err,(read_row _ _ (mem_length he)).1] at row
  rw [err,total,amount,edit_read _ _ _ (mem_length he),sum_singleton,editAt,if_pos he,
    signedValue]
  omega

theorem edit_good (plain : ∀ d ∈ edges path, d ∉ lengths path → Good path M (d,read d f))
    (change : ∀ d ∈ lengths path, Good path M (Signed M d (g d))) :
    ∀ z ∈ edited path M f g, Good path M z := by
  intro z hz
  obtain ⟨d,hd,rfl⟩ := mem_map.mp hz
  unfold editAt
  split
  · rename_i h
    exact change _ h
  · rename_i h
    exact plain _ hd h

private theorem fixed_labels (path : Bool) (M : ℤ) (f : Pot) (g : Edge → ℤ) :
    ((edited path M f g).map (actual path M)).Perm
      (((edges path).filter (· ∉ lengths path)).map (fun e => decode path M e (read e f)) ++
        (lengths path).map (fun e => Asset.length |g e|)) := by
  have p := (filter_append_perm (· ∉ lengths path) (edges path)).symm.map
    (fun e => decode path M e (editAt path M f g e))
  have eq : ((edges path).filter (fun e => !decide (e ∉ lengths path))) = lengths path := by
    cases path <;> decide
  rw [eq,map_append] at p
  rw [edited,map_map]
  refine p.trans (Perm.of_eq ?_)
  congr 1
  · exact map_congr_left (fun d hd => by rw [editAt,if_neg (of_decide_eq_true (mem_filter.mp hd).2)])
  · exact map_congr_left (fun d hd => by rw [editAt,if_pos hd]; exact actual_signed hd M (g d))

theorem edit_assets
    (eq : ((lengths path).map (fun e => |g e|)).Perm
      ((lengths path).map (fun e => |signedValue M f e|))) :
    ((edited path M f g).map (actual path M)).Perm ((ports path f).map (actual path M)) := by
  have back : edited path M f (signedValue M f) = ports path f := by
    rw [edited,ports]
    apply map_congr_left
    intro d _
    unfold editAt signedValue
    split <;> simp
  have p := fixed_labels path M f (signedValue M f)
  rw [back] at p
  have q := eq.map Asset.length
  rw [map_map,map_map] at q
  exact (fixed_labels path M f g).trans ((q.append_left _).trans p.symm)

#print axioms edit_error
#print axioms edit_assets

end Cut.MixRepair
