import Cut.JoinStemWalk

/-!
The prescribed forest on rank vertices. Each incidence starts at
a principal vertex and ends at a mark. Each exceptional path consists
of two extensions and the edge between their starting points.
-/

namespace Cut.Join.Grid

open G57

def alternate (c : Bool) (t : ℕ) := if t%2 = 0 then c else !c

def pathVertex (s c : Bool) (r : ℕ → ℕ) (t : ℕ) : Vertex := ⟨s,alternate c t,r t⟩

def sequence (s c : Bool) (r : ℕ → ℕ) (n : ℕ) : List Step :=
  (List.range n).map (fun i => (pathVertex s c r i,pathVertex s c r (i+1)))

namespace Initial

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

structure Placement (W Q : ℕ) where
  u : Ranks (Leg m)
  v : Ranks (Leg m)
  r : Bool → Ranks (Task m)
  parameters : Parameters p K J B E h g W Q
  anchors : I.Anchored W Q u v
  bands : ∀ s, I.Banded W Q u v s (r s)

theorem placement (a : Parameters p K J B E h g W Q) : Nonempty (I.Placement W Q) := by
  obtain ⟨u,v,r,ha,hb⟩ := I.place_bands a
  exact ⟨u,v,r,a,ha,hb⟩

def principal (x : Principal m) : Vertex := ⟨I.side x,I.color x,I.rank (I.side x) x⟩
def primary (x : Principal m) := (I.principal x).label I.u

def special (i : Fin m) (b : Bool) : Vertex := ⟨true,I.exColor i,I.exRank (i,b)⟩

def assignedLeg (i : Fin m) (x : Principal m) : Leg m :=
  (i,if i = I.cut then false else decide (x = I.kid i))

def endpoint (j : ℕ) (b : Bool) := attached p I.name j b
def endTask (j : ℕ) (b : Bool) := incidence (I.assignedLeg (I.name j) (I.endpoint j b))

noncomputable def extras := (Finset.univ.filter (fun i : Fin m => i.val < I.d)).toList

noncomputable def midColor (W : ℕ) (s : Bool) (z : Leg m) :=
  alternate (I.color (I.port s z)) (I.depth W s z.1)

namespace Placement

variable {I} (d : I.Placement W Q)

def anchorRanks (z : Leg m) (t : ℕ) :=
  if t = 0 then I.rank false (I.rootAt false) else d.v (z,1)

noncomputable def beforeRanks (z : Leg m) :=
  if z.1 = I.cut then d.anchorRanks z else I.armRanks W d.u d.v z

noncomputable def approach (s : Bool) (z : Leg m) :=
  if s then ([] : List Step) else
    sequence false (I.color (I.port false z)) (d.beforeRanks z) (I.depth W false z.1)

def runRanks (s : Bool) (y : Task m) (t : ℕ) := d.r s (y,t)

noncomputable def runLength (s : Bool) (y : Task m) := (I.nextPath W d.v s y).n

noncomputable def middle (s : Bool) (i : Fin m) :=
  sequence s (I.midColor W s (i,false)) (d.runRanks s (remainder i))
    (d.runLength s (remainder i)+1)

noncomputable def chain (i : Fin m) : List Step :=
  let s := I.side (I.kid i)
  if L.len i = 1 then [(I.principal (I.parent (I.kid i)),I.principal (I.kid i))]
  else if s = false ∧ L.len i ≤ Q then
    sequence false (I.color (I.parent (I.kid i))) (I.shortRanks d.u i) (L.len i)
  else d.approach s (i,false) ++ d.middle s i ++ reverseSteps (d.approach s (i,true))

noncomputable def directed (i : Fin m) :=
  if I.kid i = some i then reverseSteps (d.chain i) else d.chain i

noncomputable def endRank (s : Bool) (y : Task m) := I.lastRank W Q d.v s (d.r s) y

noncomputable def key (s : Bool) (y : Task m) := I.lastKey W Q d.v s (d.r s) y

noncomputable def finish (s : Bool) (y : Task m) : Vertex := ⟨s,s,d.endRank s y⟩

noncomputable def extension (s c : Bool) (y : Task m) : List Step :=
  sequence s c (d.runRanks s y) (d.runLength s y) ++
    [(pathVertex s c (d.runRanks s y) (d.runLength s y),d.finish s y)]

noncomputable def stem (s : Bool) (z : Leg m) :=
  d.approach s z ++ d.extension s (I.midColor W s z) (incidence z)

noncomputable def twigSteps (j : ℕ) (b : Bool) :=
  d.stem (I.side (I.endpoint j b)) (I.assignedLeg (I.name j) (I.endpoint j b))

noncomputable def auxSteps (i : Fin m) :=
  reverseSteps (d.extension true (I.exColor i) (extra (i,false))) ++
    [(I.special i false,I.special i true)] ++ d.extension true (I.exColor i) (extra (i,true))

noncomputable def steps :=
  I.short.flatMap d.directed ++
    ((List.range I.n).flatMap (fun j => d.twigSteps j false ++ d.twigSteps j true) ++
      I.extras.flatMap d.auxSteps)

noncomputable def points : List Vertex :=
  (I.principal none :: (List.finRange m).map (fun i => I.principal (some i))) ++
    I.short.flatMap (fun i => ((d.directed i).map Prod.fst).tail) ++
    (List.range I.n).flatMap (fun j =>
      (d.twigSteps j false).map Prod.snd ++ (d.twigSteps j true).map Prod.snd) ++
    I.extras.flatMap (fun i => (d.auxSteps i).map Prod.fst ++ [d.finish true (extra (i,true))])

noncomputable def markIndices (s : Bool) :=
  (List.range I.n).flatMap (fun j =>
    (if I.side (I.endpoint j false) = s then [d.endRank s (I.endTask j false)] else []) ++
    (if I.side (I.endpoint j true) = s then [d.endRank s (I.endTask j true)] else [])) ++
    (if s then I.extras.flatMap (fun i =>
      [d.endRank true (extra (i,false)),d.endRank true (extra (i,true))]) else [])

noncomputable def used (s : Bool) : Used :=
  ⟨(d.points.filter (fun x => x.side == s && x.color == s)).map Vertex.rank,
   (d.points.filter (fun x => x.side == s && x.color != s)).map Vertex.rank,
   d.markIndices s,(d.steps.filter (fun e => e.1.side == s)).map paidEdge⟩

end Placement

#print axioms placement

end Initial

end Cut.Join.Grid
