import Cut.JoinStemSelection

/-!
Count one fixed rank or payment in one opening. The contribution of a
path excludes its first vertex and includes its last vertex.
-/

namespace Cut.Join.Grid

open List

structure Ticket where
  side : Bool
  bill : Bool
  index : ℕ

namespace Ticket

variable (a : Ticket) {x y : Vertex} {es : List Step}

def atRank (s : Bool) (i : ℕ) := if s = a.side ∧ i = a.index then 1 else 0
def node (s : Bool) (i : ℕ) := if a.bill then 0 else a.atRank s i
def sumAt (s : Bool) (i : ℕ) := if a.bill then a.atRank s i else 0
def vertex (v : Vertex) := a.node v.side v.rank
def edge (e : Step) := a.sumAt e.1.side (paidEdge e).payment
def charge (e : Step) := a.edge e + a.vertex e.2
def trace (es : List Step) := (es.map a.charge).sum
def vertices (xs : List Vertex) := (xs.map a.vertex).sum
def edges (es : List Step) := (es.map a.edge).sum

theorem count (xs : List ℕ) : (xs.map (a.atRank a.side)).sum = xs.count a.index := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [map_cons,sum_cons,ih,count_cons]; simp [atRank,Nat.add_comm]

theorem trace_append (es fs : List Step) : a.trace (es ++ fs) = a.trace es + a.trace fs := by
  simp [trace]

theorem trace_split (es : List Step) :
    a.trace es = a.edges es + a.vertices (es.map Prod.snd) := by
  unfold trace charge edges vertices
  rw [map_map,sum_map_add]
  rfl

theorem cross_edge (he : x.color ≠ y.color) :
    a.edge (x,y) = a.sumAt x.side (x.rank+y.rank) := by
  simp only [edge,paidEdge,if_neg he]
  split <;> simp [Opening.Edge.payment,Nat.add_comm]

theorem interior (hx : es.map Prod.fst ++ [y] = x :: es.map Prod.snd) (hn : 0 < es.length) :
    a.edges es + a.vertices (es.map Prod.fst).tail + a.vertex y = a.trace es := by
  rw [trace_split]
  cases es with
  | nil => simp at hn
  | cons e es =>
    rw [map_cons,map_cons,cons_append] at hx
    simp only [map_cons,tail_cons,vertices,sum_cons]
    have h := congrArg (fun vs => a.vertices vs) (cons.inj hx).2
    simp only [vertices,map_append,sum_append,map_cons,map_nil,sum_cons,sum_nil] at h
    omega

theorem rev (hx : es.map Prod.fst ++ [y] = x :: es.map Prod.snd)
    (hc : ∀ e ∈ es, crossing e) :
    a.trace (reverseSteps es) + a.vertex y = a.trace es + a.vertex x := by
  have eq : a.edges (reverseSteps es) = a.edges es := by
    rw [edges,reverseSteps,map_map,map_reverse,sum_reverse]
    unfold edges
    congr 1
    apply map_congr_left
    rintro ⟨u,v⟩ h
    obtain ⟨hs,he⟩ := hc _ h
    change a.edge (v,u) = a.edge (u,v)
    rw [a.cross_edge he.symm,a.cross_edge he,Nat.add_comm]
    exact congrArg (fun s => a.sumAt s _) hs.symm
  have h := congrArg (fun vs => a.vertices vs) hx
  simp only [vertices,map_append,sum_append,map_cons,map_nil,sum_cons,sum_nil] at h
  have v : a.vertices ((reverseSteps es).map Prod.snd) = a.vertices (es.map Prod.fst) := by
    simp only [vertices,reverseSteps,map_map,map_reverse,sum_reverse]
    rfl
  rw [trace_split,trace_split,eq,v]
  unfold vertices
  omega

def through (s : Bool) (r : ℕ → ℕ) (n : ℕ) :=
  ∑ t ∈ Finset.range n, (a.sumAt s (r t+r (t+1)) + a.node s (r (t+1)))

theorem trace_sequence (s c : Bool) (r : ℕ → ℕ) (n : ℕ) :
    a.trace (sequence s c r n) = a.through s r n := by
  induction n with
  | zero => simp [sequence,through,trace]
  | succ n ih =>
    rw [sequence,range_succ,map_append,trace_append]
    change a.trace (sequence s c r n) + _ = _
    rw [ih,through,through,Finset.sum_range_succ]
    apply congrArg (_ + ·)
    simp only [map_cons,map_nil,trace,sum_nil,sum_cons,Nat.add_zero,charge,
      a.cross_edge (show (pathVertex s c r n).color ≠ (pathVertex s c r (n+1)).color from
        alternate_next c n)]
    rfl

theorem through_congr {r t : ℕ → ℕ} {n : ℕ} (s : Bool)
    (h : ∀ i, i ≤ n → r i = t i) : a.through s r n = a.through s t n := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h i (by omega),h (i+1) this]

#print axioms trace_sequence
#print axioms rev

end Ticket

end Cut.Join.Grid
