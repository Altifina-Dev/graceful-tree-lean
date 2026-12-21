import Cut.MixRepairOrders

/-!
Physical assets of a window. An anchor is a single object, with
two ordered ends on a path. A leaf records its sole anchor twice
in that field and uses a single label. Lengths are unsigned.
-/

namespace Cut.MixRepair
open Rotation Rotation.Point List

inductive Asset
  | anchor (a b : ℤ)
  | label (x : ℤ)
  | length (d : ℤ)
  deriving Repr, DecidableEq

structure Row where
  a : ℤ
  x : ℤ
  y : ℤ
  b : ℤ
  deriving Repr, DecidableEq

def Asset.labels (path : Bool) : Asset → List ℤ
  | anchor a b => if path then [a,b] else [a]
  | label x => [x]
  | length _ => []

def Asset.lengths : Asset → List ℤ
  | length d => [d]
  | _ => []

def Asset.Allowed (path : Bool) (M : ℤ) : Asset → Prop
  | anchor a b =>
    if path then 45*M ≤ 100*a ∧ 100*a ≤ 55*M ∧ 45*M ≤ 100*b ∧ 100*b ≤ 55*M
    else a = b ∧ 1 ≤ a ∧ a ≤ M
  | label x => (if path then 0 else 1) ≤ x ∧ x ≤ M
  | length d => 1 ≤ d ∧ 5*d ≤ 4*M

def Row.assets (path : Bool) (u : Row) : List Asset :=
  if path then [.anchor u.a u.b,.label u.x,.label u.y,
    .length |u.x-u.a|,.length |u.y-u.x|,.length |u.b-u.y|]
  else [.anchor u.a u.a,.length |u.x-u.a|,.label u.x]

def inventory (path : Bool) (rows : List Row) := rows.flatMap (Row.assets path)

structure Legal (path : Bool) (M : ℤ) (xs : List Asset) : Prop where
  allowed : ∀ a ∈ xs, a.Allowed path M
  labels : (xs.flatMap (Asset.labels path)).Nodup
  lengths : (xs.flatMap Asset.lengths).Nodup

def Row.Valid (path : Bool) (M : ℤ) (u : Row) := Legal path M (u.assets path)

def centerA (M : ℤ) := 500*M/1000
def centerX (M : ℤ) := 501*M/1000
def centerY (M : ℤ) := 503*M/1000
def centerB (M : ℤ) := 499*M/1000
def gap (M : ℤ) := centerB M-centerA M

def signedCenter (M : ℤ) (e : Edge) : ℤ :=
  if e = (r,q) then centerX M-centerA M
  else if e = (t,r) then centerY M-centerX M
  else centerB M-centerY M

def decode (path : Bool) (M : ℤ) (e : Edge) (d : ℤ) : Asset :=
  if e = (q,p) then .anchor (centerA M+d) ((if path then centerB M else centerA M)+d)
  else if e = (p,r) then .label (centerX M-d)
  else if e = (r,p) then .label (centerX M+d)
  else if e = (t,p) then .label (centerY M+d)
  else .length |signedCenter M e+d|

def realize (path : Bool) (M : ℤ) (f : Pot) : Row :=
  ⟨centerA M+read (q,p) f, centerX M+read (r,p) f,
   centerY M+read (t,p) f, (if path then centerB M else centerA M)+read (q,p) f⟩

def entries (path : Bool) (M : ℤ) (xs : Orders) :=
  (edges path).flatMap (fun e => (xs e).map (decode path M e))

def columns (fs : List Pot) : Orders := fun e => fs.map (read e)

variable {path : Bool} {M : ℤ} {xs ys : List Asset} {fs : List Pot}

theorem Legal.perm (h : Legal path M xs) (p : xs.Perm ys) : Legal path M ys :=
  ⟨fun _ ha => h.allowed _ (p.symm.subset ha),(p.flatMap_right _).nodup h.labels,
    (p.flatMap_right _).nodup h.lengths⟩

theorem Legal.sublist (h : Legal path M xs) (p : ys <+ xs) : Legal path M ys :=
  ⟨fun _ ha => h.allowed _ (p.subset ha),(p.flatMap _).nodup h.labels,
    (p.flatMap _).nodup h.lengths⟩

theorem Legal.valid {us : List Row} (h : Legal path M (inventory path us))
    (u : Row) (hu : u ∈ us) : u.Valid path M := by
  obtain ⟨as,bs,rfl⟩ := append_of_mem hu
  simp only [inventory,flatMap_append,flatMap_cons] at h
  exact h.sublist ((sublist_append_left ..).trans (sublist_append_right ..))

theorem realize_assets (path : Bool) (M : ℤ) (f : Pot) :
    (realize path M f).assets path =
      (edges path).map (fun e => decode path M e (read e f)) := by
  cases path <;>
    simp [Row.assets,realize,edges,three,six,decode,signedCenter,Rotation.read,col,
      abs_eq_max_neg] <;> omega

theorem inventory_realize (path : Bool) (M : ℤ) (fs : List Pot) :
    (inventory path (fs.map (realize path M))).Perm (entries path M (columns fs)) := by
  have p := transpose fs (edges path) (fun f e => [decode path M e (read e f)])
  simp only [← map_eq_flatMap] at p
  rw [inventory,flatMap_map]
  simpa only [entries,columns,map_map,Function.comp_def,realize_assets] using p

theorem entries_perm {us vs : Orders} (M : ℤ)
    (p : ∀ e ∈ edges path, (us e).Perm (vs e)) :
    (entries path M us).Perm (entries path M vs) :=
  Perm.flatMap_left _ (fun _ he => (p _ he).map _)

theorem entries_append (path : Bool) (M : ℤ) (us vs : Orders) :
    (entries path M (fun e => us e ++ vs e)).Perm (entries path M us ++ entries path M vs) := by
  unfold entries
  simp only [map_append]
  exact (flatMap_append_perm _ _ _).symm

#print axioms inventory_realize
#print axioms Legal.valid

end Cut.MixRepair
