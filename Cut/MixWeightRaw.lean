import Cut.MixWeightForest

/-! A simultaneous product of old component seeds followed by
conditionally independent rank updates at all mobile vertices. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)

def old (t : J → ℤ) (x : V) := turn d.H (L.flip x) (t (L.seed x))

def update (t : J → ℤ) (x : V) := d.split (L.role x) (L.old d t x)

variable [Fintype J] [DecidableEq J]

def seeds (J : Type*) [Fintype J] [DecidableEq J] := Pick.menus (fun _ : J => uniform d.h)

theorem one_seed (x : V) (f : ℤ → ℝ) :
    (seeds d J).avg (fun t => f (L.old d t x)) = base d.H f := by
  unfold seeds old
  rw [Pick.menus_single _ (L.seed x) (fun u => f (turn d.H (L.flip x) u))]
  exact turn_avg d.h _ _

theorem two_seeds {x y : V} (ne : L.seed x ≠ L.seed y) (f : ℤ → ℤ → ℝ) :
    (seeds d J).avg (fun t => f (L.old d t x) (L.old d t y)) =
      base d.H (fun a => base d.H (f a)) := by
  unfold seeds old
  rw [read_pair _ ne (fun a b => f (turn d.H (L.flip x) a) (turn d.H (L.flip y) b))]
  simp_rw [turn_avg d.h]
  exact turn_avg d.h _ (fun a => base d.H (f a))

omit [Fintype J] [DecidableEq J] in
theorem opposite {x y : V} (e : L.seed x = L.seed y) (b : L.flip x ≠ L.flip y)
    (t : J → ℤ) : L.old d t y = d.H-1-L.old d t x := by
  simp only [old,e,turn]
  split_ifs <;> first | omega | simp_all

variable [Fintype V] [DecidableEq V]

def raw := (seeds d J).bind fun t => Pick.menus (L.update d t)

theorem raw_label (x : V) (f : ℤ → ℝ) :
    (L.raw d).avg (fun z => f (z x)) = (d.p.tested (L.role x) true).test d.H f := by
  rw [raw,Pick.Law.avg_bind,← d.split_avg]
  simp only [Pick.menus_single,update,if_true]
  exact L.one_seed d x (fun u => (d.split (L.role x) u).avg f)

theorem raw_separate {x y : V} (ne : L.seed x ≠ L.seed y)
    (a : L.role x = none) (b : L.role y = none) (f : ℤ → ℤ → ℝ) :
    (L.raw d).avg (fun z => f (z x) (z y)) = base d.H (fun u => base d.H (f u)) := by
  have n : x ≠ y := fun e => ne (congrArg L.seed e)
  rw [raw,Pick.Law.avg_bind]
  simp only [read_pair _ n f,update,a,b,Draw.split,Pick.Law.avg_point]
  exact L.two_seeds d ne f

theorem raw_paired {x y : V} (e : L.seed x = L.seed y)
    (b : L.flip x ≠ L.flip y) (a : L.role y = none) (f : ℤ → ℝ) :
    (L.raw d).avg (fun z => f |z y-z x|) = (d.p.tested (L.role x) false).test d.H f := by
  have n : x ≠ y := fun c => b (congrArg L.flip c)
  rw [raw,Pick.Law.avg_bind,← d.split_avg]
  simp only [read_pair _ n (fun u v => f |v-u|),update,a,L.opposite d e b,
    Bool.false_eq_true,if_false]
  simp only [show ∀ u, d.split none u = Pick.Law.point u from fun _ => rfl,Pick.Law.avg_point]
  exact L.one_seed d x (fun u => (d.split (L.role x) u).avg (fun v => f |d.H-1-u-v|))

theorem raw_mobile {x y : V} (m : L.Admissible (.mobile x y)) (f : ℤ → ℝ) :
    (L.raw d).avg (fun z => f |z y-z x|) = (L.law d.p (.mobile x y)).test d.H f := by
  obtain ⟨_,_,a,b⟩ := m
  simp only [law,tag]
  split
  · next e =>
      rw [if_pos e] at b
      exact L.raw_paired d e b a f
  · next e =>
      rw [if_neg e] at b
      exact L.raw_separate d (Ne.symm e) a b (fun u v => f |u-v|)

#print axioms raw_label
#print axioms raw_mobile
end Layout

end Cut.MixWeight
