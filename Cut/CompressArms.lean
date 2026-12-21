import Cut.CompressReduced

/-!
The directed records of a shortened edge start at opposite
ends. Read one arm forwards and one backwards. The central
edge supplies the length already paid by the old link.
-/

namespace Cut.Compress

open G57 List Restore.Signed

def span : ℤ → List ℤ → ℤ → List ℤ
  | p, [], q => [mag (p-q)]
  | p, x::xs, q => mag (p-x) :: span x xs q

theorem span_last (p q t : ℤ) (xs : List ℤ) :
    span p (xs ++ [t]) q = span p xs t ++ [mag (q-t)] := by
  induction xs generalizing p with
  | nil => simp [span,mag,abs_sub_comm]
  | cons x xs ih => rw [cons_append,span,span,cons_append,ih]

theorem Up.actual {V : Type*} {R : Rooting V} {x y : V} {xs : List V}
    (h : Up R.parent y (x::xs)) (g : V → ℤ) :
    ((x::xs).map (cost R g)) = span (g x) (xs.map g) (g y) := by
  induction xs generalizing x with
  | nil =>
    have e : R.parent x = y := h.1
    simp [span,cost,e]
  | cons z zs ih =>
    have e : R.parent x = z := h.1
    rw [map_cons,map_cons (f := g),span,ih h.2]
    simp only [cost,e]

inductive Arm : Anchor → Anchor → List Edge → Prop
  | nil (p) : Arm p p []
  | cons {t p q L} (h : Arm (placed t) q L) : Arm p q (⟨p,t⟩ :: L)

namespace Arm

variable {p q : Anchor} {L : List Edge}

theorem left (h : Arm p q L) (a Q t : ℤ) (xs : List ℤ) :
    span (p.label a Q) (L.map (Edge.atLabel a Q) ++ xs) t =
      L.map (Edge.length a Q) ++ span (q.label a Q) xs t := by
  induction h with
  | nil => rfl
  | cons h ih =>
    rw [map_cons,cons_append,span,map_cons,cons_append]
    congr 1
    simp [Edge.length,mag,abs_sub_comm]

theorem right (h : Arm p q L) (a Q t : ℤ) (xs : List ℤ) :
    span t (xs ++ (L.map (Edge.atLabel a Q)).reverse) (p.label a Q) =
      span t xs (q.label a Q) ++ (L.map (Edge.length a Q)).reverse := by
  induction h with
  | nil => simp
  | cons h ih =>
    rw [map_cons,reverse_cons,← append_assoc,span_last,map_cons,reverse_cons,← append_assoc]
    congr 1
    simp [Edge.length,mag,abs_sub_comm]

end Arm

def arm (p : Anchor) (s t : ℤ) :=
  path p s ++ path (placed (p.x-2*s)) t

theorem arm_size (p : Anchor) (s t : ℤ) : (arm p s t).length = 6 := rfl

theorem arm_valid (p : Anchor) (s t u : ℤ) (e : p.x-2*s-2*t = u) :
    Arm p (placed u) (arm p s t) := by
  subst u
  exact .cons (.cons (.cons (.cons (.cons (.cons (.nil _))))))

theorem step_parts (p q : Anchor) (s : ℤ) :
    step p q s = arm p s (7*s) ++ arm q (3*s) (5*s) := by
  unfold step arm
  rw [show 2*(3*s) = 6*s by omega]

theorem span_step (p q : Anchor) (s a Q : ℤ) (xs : List ℤ) :
    (span (p.label a Q)
      ((arm p s (7*s)).map (Edge.atLabel a Q) ++
        (xs ++ ((arm q (3*s) (5*s)).map (Edge.atLabel a Q)).reverse))
      (q.label a Q)).Perm
      ((step p q s).map (Edge.length a Q) ++
        span ((next p s).label a Q) xs ((next q s).label a Q)) := by
  have l : Arm p (next p s) (arm p s (7*s)) := arm_valid _ _ _ _ (by omega)
  have r : Arm q (next q s) (arm q (3*s) (5*s)) := arm_valid _ _ _ _ (by omega)
  rw [l.left,r.right,step_parts,map_append,append_assoc]
  exact ((reverse_perm _).append_left _ |>.trans perm_append_comm).append_left _

#print axioms span_step

end Cut.Compress
