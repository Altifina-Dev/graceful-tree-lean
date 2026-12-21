import Cut.MixRepairApart

/-!
Only the prescribed entry can touch an end of the label interval.
Consequently all the labels can be shifted together in one of the
two directions, with the same margin for leaves and paths.
-/

namespace Cut.MixRepair
open Rotation List

variable {path : Bool} {M K s : ℤ} {z : Port} {u : Row}

def Row.locations (path : Bool) (u : Row) :=
  if path then [u.a,u.x,u.y,u.b] else [u.a,u.x]

theorem row_locations (path : Bool) (u : Row) (x : ℤ) :
    x ∈ u.locations path ↔ x ∈ (u.assets path).flatMap (Asset.labels path) := by
  cases path <;> simp [Row.locations,Row.assets,Asset.labels]
  tauto

theorem single_margin (hm : 1000*K ≤ M) {a : Asset}
    (allow : a.Allowed path M) :
    (∀ x ∈ a.labels path, 0 ≤ x ∧ x ≤ M-16*K) ∨
    (∀ x ∈ a.labels path, 16*K ≤ x ∧ x ≤ M) := by
  cases path <;> cases a <;> simp [Asset.Allowed,Asset.labels] at allow ⊢ <;> omega

theorem free_margin (hk : 100000 ≤ K) (hm : 1000*K ≤ M) {v : Port}
    (a : z ∈ tags path M) (seed : s ∈ seeds path M K z)
    (open' : v ∈ rest path z (origin path M z s)) :
    ∀ x ∈ (actual path M v).labels path, 16*K ≤ x ∧ x ≤ M-16*K := by
  have sm := (candidate_free hk (by omega) a seed open').range
  have edge := (mem_ports.mp (mem_rest.mp open').1).1
  obtain ⟨e,d⟩ := v
  cases path <;> simp [edges,three,six] at edge <;>
    rcases edge with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [actual,decode,Asset.labels,centerA,centerB,centerX,centerY,abs_eq_max_neg] at sm ⊢ <;>
      omega

theorem candidate_margin (hk : 100000 ≤ K) (hm : 1000*K ≤ M)
    (a : z ∈ tags path M) (seed : s ∈ seeds path M K z) :
    (∀ x ∈ (candidate path M z s).locations path, 0 ≤ x ∧ x ≤ M-16*K) ∨
    (∀ x ∈ (candidate path M z s).locations path, 16*K ≤ x ∧ x ≤ M) := by
  have h := mem_tags.mp a
  have all (x : ℤ) (hx : x ∈ (candidate path M z s).locations path) :
      x ∈ (actual path M z).labels path ∨ (16*K ≤ x ∧ x ≤ M-16*K) := by
    obtain ⟨b,hb,m⟩ := mem_flatMap.mp ((row_locations ..).mp hx)
    rcases mem_cons.mp ((candidate_assets M s h.1).subset hb) with rfl|p
    · exact .inl m
    obtain ⟨v,hv,rfl⟩ := mem_map.mp p
    exact .inr (free_margin hk hm a seed hv x m)
  rcases single_margin hm h.2.2.2.1 with left|right
  · exact .inl (fun x hx => (all x hx).elim (left x) (fun m => by omega))
  · exact .inr (fun x hx => (all x hx).elim (right x) (fun m => by omega))

#print axioms candidate_margin

end Cut.MixRepair
