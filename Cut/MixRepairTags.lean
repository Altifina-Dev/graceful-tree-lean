import Cut.MixRepairAssets
import Cut.MixRepairTerminal

/-!
Use lists of tagged displacements while opening rows. A single
permutation of the tagged entries records all column identities.
Only at the end do we forget the sign and pass to actual assets.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

def actual (path : Bool) (M : ℤ) (z : Port) := decode path M z.1 z.2
def contents (path : Bool) (fs : List Pot) := fs.flatMap (ports path)

variable {path : Bool} {M K : ℤ} {s : ℕ} {S : Pot} {us vs : List Port}

theorem extract_perm (h : us.Perm vs) (e : Edge) : (extract e us).Perm (extract e vs) :=
  (h.filter _).map _

theorem mem_ports {z : Port} {f : Pot} :
    z ∈ ports path f ↔ z.1 ∈ edges path ∧ read z.1 f = z.2 := by
  cases z
  simp [ports,-Prod.exists]

theorem ports_nd (path : Bool) (f : Pot) : (ports path f).Nodup :=
  (edges_nodup path).map (fun _ _ h => congrArg Prod.fst h)

theorem contents_eq (path : Bool) (fs : List Pot) :
    (contents path fs).Perm (collect (edges path) (columns fs)) := list_ports _ _

theorem extract_contents (fs : List Pot) {e : Edge} (he : e ∈ edges path) :
    (extract e (contents path fs)).Perm (fs.map (read e)) := by
  have p := extract_perm (contents_eq path fs) e
  rw [extract_collect (edges_nodup _),if_pos he] at p
  exact p

theorem contents_valid (path : Bool) (fs : List Pot) (z : Port)
    (hz : z ∈ contents path fs) : z.1 ∈ edges path := by
  obtain ⟨f,_,m⟩ := mem_flatMap.mp hz
  exact (mem_ports.mp m).1

theorem actual_contents (path : Bool) (M : ℤ) (fs : List Pot) :
    (contents path fs).map (actual path M) = inventory path (fs.map (realize path M)) := by
  unfold contents inventory
  rw [map_flatMap,flatMap_map]
  apply flatMap_congr
  intro f _
  rw [realize_assets,ports,map_map]
  rfl

theorem collect_perm {xs ys : Orders} {es : List Edge} (p : ∀ e ∈ es, (xs e).Perm (ys e)) :
    (collect es xs).Perm (collect es ys) :=
  Perm.flatMap_left _ (fun _ he => (p _ he).map _)

theorem collect_append (es : List Edge) (xs ys : Orders) :
    (collect es (fun e => xs e ++ ys e)).Perm (collect es xs ++ collect es ys) := by
  simp only [collect,tagged,map_append]
  exact (flatMap_append_perm _ _ _).symm

theorem extract_all (h : ∀ z ∈ us, z.1 ∈ edges path) :
    (collect (edges path) (fun e => extract e us)).Perm us := by
  induction us with
  | nil =>
    simp [extract,collect,tagged]
  | cons z us ih =>
    have m := h z mem_cons_self
    specialize ih fun x hx => h _ (mem_cons_of_mem _ hx)
    let single (e : Edge) := extract e [z]
    have eq : collect (edges path) single = [z] := by
      obtain ⟨e,x⟩ := z
      cases path <;> simp [edges,three,six] at m <;>
        rcases m with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
          simp [single,extract,edges,three,six,collect,tagged]
    have per := collect_append (edges path) single (fun e => extract e us)
    rw [eq] at per
    have same : (fun e => extract e (z::us)) = (fun e => single e ++ extract e us) := by
      funext e
      exact extract_append _ [z] _
    rw [same]
    exact per.trans (ih.cons _)

theorem terminal_tags {intact : List Port} (hk : 10 ≤ K)
    (h : Rich (6*s+3) K (edges path) (fun e x => (e,x) ∈ intact))
    (valid : ∀ z ∈ us, z.1 ∈ edges path)
    (bal : Balanced path (fun e => extract e us) s S)
    (small : ∀ z ∈ us, Within K z.2) :
    ∃ fs, (contents path fs).Perm (us ++ contents path (packets path K intact)) := by
  have bound : Small path K (fun e => extract e us) := by
    intro e _ x hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    exact small _ (mem_filter.mp hz).1
  obtain ⟨fs,p⟩ := terminal_intact hk h bal bound
  let ys := packets path K intact
  refine ⟨fs,(contents_eq path fs).trans ?_⟩
  have cols := collect_perm (xs := columns fs) (ys := fun e => extract e us ++ columns ys e) p
  exact cols.trans ((collect_append (edges path) _ _).trans
    ((extract_all valid).append (contents_eq path ys).symm))

#print axioms terminal_tags
#print axioms actual_contents

end Cut.MixRepair
