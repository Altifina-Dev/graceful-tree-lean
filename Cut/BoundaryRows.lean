import Cut.BoundaryCounts
import Cut.BalanceDepthBase

/-!
Count the interior rows in the frame used by the complementary
placement. Ordinary vertices, known edges and internal edges are
even. A task supplies exactly one mate in its own grid.
-/

namespace Cut.Boundary
open ScaleHigh BalanceDepth List

variable {V C : Type*} {f : Frame V C} {S : ℤ}

def neighbors (f : Frame V C) (vs : List V) := vs.flatMap (fun x => (f.old x).toList)
def attached (f : Frame V C) (vs : List V) := vs.flatMap (fun x => (f.task x).toList)

private def laneCount (i e : Bool) (rs : List (Row V)) :=
  (rs.filter (fun r => r.lane == (i,e))).length

private def ordinary (i e b : Bool) (n : ℕ) :=
  if i = b ∧ parity e = 0 then n else 0

private theorem lane_append (i e : Bool) (xs ys : List (Row V)) :
    laneCount i e (xs ++ ys) = laneCount i e xs + laneCount i e ys := by
  simp [laneCount]

private theorem ordinary_add (i e b : Bool) (n m : ℕ) :
    ordinary i e b (n+m) = ordinary i e b n + ordinary i e b m := by
  unfold ordinary
  split <;> simp

private theorem site_count (i e : Bool) (x : V) :
    laneCount i e [Row.site x] = ordinary i e true 1 := by
  cases i <;> cases e <;> rfl

private theorem old_count (i e : Bool) (x : V)
    (even : ∀ u, f.old x = some u → u.depth % 2 = 0) :
    laneCount i e ((f.old x).toList.map (Row.closed x)) =
      ordinary i e false (f.old x).toList.length := by
  cases h : f.old x with
  | none => cases i <;> cases e <;> rfl
  | some u =>
    have lane := Row.closed_lane x u (even u h)
    cases i <;> cases e <;> simp [laneCount,lane,ordinary,parity]

private theorem task_count (i e : Bool) (x : V) (u : Option Task) :
    laneCount i e (u.toList.map (Row.mate x)) =
      countGrid (parity e) (requests u.toList (!i)) := by
  cases u with
  | none => rfl
  | some u =>
    have grid0 : u.depth%2 = 0 ∨ u.depth%2 = 1 := by omega
    rcases grid0 with g|g <;> cases side : u.isInput <;> cases i <;> cases e <;>
      simp [laneCount,Row.mate_lane,parity,countGrid,requests,grid,Task.endpoint_depth,g,side]

private theorem edge_count (i e : Bool) (es : List (V × V)) :
    laneCount i e (es.map (fun p => Row.internal p.1 p.2)) = ordinary i e false es.length := by
  induction es with
  | nil => cases i <;> cases e <;> rfl
  | cons p es ih =>
    rw [map_cons,← singleton_append,lane_append,ih,length_cons,Nat.add_comm es.length,ordinary_add]
    cases i <;> cases e <;> rfl

private theorem singles_count (i e : Bool) (vs : List V)
    (even : ∀ x u, f.old x = some u → u.depth % 2 = 0) :
    laneCount i e (vs.flatMap f.singles) = ordinary i e true vs.length +
      ordinary i e false (neighbors f vs).length +
      countGrid (parity e) (requests (attached f vs) (!i)) := by
  induction vs with
  | nil => cases i <;> cases e <;> rfl
  | cons x vs ih =>
    have a : attached f (x :: vs) = (f.task x).toList ++ attached f vs := by
      simp only [attached,flatMap_cons]
    have b : neighbors f (x :: vs) = (f.old x).toList ++ neighbors f vs := by
      simp only [neighbors,flatMap_cons]
    rw [flatMap_cons,lane_append,ih,Frame.singles,lane_append,lane_append,site_count,
      old_count i e x (even x),task_count,a,b,count_requests_append,length_append,ordinary_add,
      length_cons,ordinary_add]
    omega

noncomputable def vertices (V : Type*) [Fintype V] := (Finset.univ : Finset V).toList

theorem vertices_length (V : Type*) [Fintype V] : (vertices V).length = Fintype.card V := by
  simp [vertices]

theorem mem_vertices [Fintype V] (x : V) : x ∈ vertices V := by simp [vertices]

theorem attached_le (f : Frame V C) (vs : List V) :
    (attached f vs).length ≤ vs.length := by
  induction vs with
  | nil => exact le_rfl
  | cons x vs ih =>
    have a : attached f (x :: vs) = (f.task x).toList ++ attached f vs := by
      simp only [attached,flatMap_cons]
    rw [a,length_append,length_cons]
    cases f.task x <;> simp <;> omega

theorem demand_size [Fintype V] (i e : Bool)
    (even : ∀ x u, f.old x = some u → u.depth % 2 = 0) :
    (f.demands (i,e)).length =
      (if parity e = 0 then
        if i then Fintype.card V else (neighbors f (vertices V)).length + f.edges.length
       else 0) +
      countGrid (parity e) (requests (attached f (vertices V)) (!i)) := by
  change laneCount i e ((vertices V).flatMap f.singles ++
    f.edges.map (fun p => Row.internal p.1 p.2)) = _
  rw [lane_append,singles_count _ _ _ even,edge_count,vertices_length]
  cases i <;> cases e <;> simp [ordinary,parity]
  omega

#print axioms demand_size

end Cut.Boundary
