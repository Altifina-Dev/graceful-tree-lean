import Cut.MixWeightDraw

/-! Local combinatorial data for a mobile forest. Orient a traded
edge from the vertex that can change. Outside the windows each
alternating piece has one seed. Every window vertex can use a
separate seed. No acyclicity assumption is needed here. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

inductive Tag
  | paired (q : Option Role)
  | contact (q : Option Role)
  | separate
  deriving DecidableEq

def Tag.law (p : Scheme) : Tag → Law
  | .paired q => p.tested q false
  | .contact q => p.tested q true
  | .separate => .separate

namespace Scheme
variable (p : Scheme)

def tagBatch (q : Role) :=
  List.replicate (p.count q * (p.deal q.1).degree q.2) (Tag.paired (some q)) ++
  List.replicate (p.count q * ((p.deal q.1).touches q.2).toNat) (Tag.contact (some q))

def tags :=
  List.replicate p.unchanged (Tag.paired none) ++ List.replicate p.oldContacts (Tag.contact none) ++
  List.replicate p.s Tag.separate ++
  (p.tagBatch (false,false) ++ p.tagBatch (false,true)) ++
  (p.tagBatch (true,false) ++ p.tagBatch (true,true))

def roles (others : ℕ) :=
  List.replicate others (none : Option Role) ++
  List.replicate p.n (some (false,false)) ++ List.replicate p.t (some (false,true)) ++
  List.replicate p.u (some (true,false)) ++ List.replicate p.v (some (true,true))

theorem tags_law : p.tags.map (Tag.law p) = p.list := by
  simp only [tags,tagBatch,List.map_append,List.map_replicate]
  rfl

theorem roles_length (others : ℕ) : (p.roles others).length = p.vertices others := by
  simp [roles,vertices,Nat.add_assoc]

end Scheme

inductive Edge (V : Type*)
  | mobile (x y : V)
  | contact (x : V) (a : ℤ)
  deriving DecidableEq

structure Layout (V J C : Type*) where
  comp : V → C
  seed : V → J
  flip : V → Bool
  role : V → Option Role

variable {V J C : Type*}

def Edge.site : Edge V → ℤ
  | .mobile _ _ => 0
  | .contact _ a => a

def Edge.read (z : V → ℤ) : Edge V → ℤ
  | .mobile x y => |z y-z x|
  | .contact x a => z x-a

namespace Layout
variable (L : Layout V J C)

def tag : Edge V → Tag
  | .mobile x y =>
    if L.seed x = L.seed y then .paired (L.role x) else .separate
  | .contact x _ => .contact (L.role x)

def law (p : Scheme) (e : Edge V) := Tag.law p (L.tag e)

def Admissible : Edge V → Prop
  | .mobile x y => x ≠ y ∧ L.comp x = L.comp y ∧ L.role y = none ∧
    (if L.seed x = L.seed y then L.flip x ≠ L.flip y else L.role x = none)
  | .contact _ _ => True

def Near (R : ℤ) (ω : ℝ) : Edge V → Prop
  | .mobile _ _ => True
  | .contact _ a => 0 ≤ a ∧ (a : ℝ) ≤ ω*(R : ℝ)

structure Regular [Fintype V] (d : Draw) (ω : ℝ) (s : Finset (Edge V)) (others : ℕ) : Prop where
  valid : ∀ e ∈ s, L.Admissible e
  small : ∀ e ∈ s, Near d.R ω e
  edges : (s.toList.map L.tag).Perm d.p.tags
  vertices : ((univ : Finset V).toList.map L.role).Perm (d.p.roles others)

theorem isContact (p : Scheme) (x y : V) : (L.law p (.mobile x y)).isContact = false := by
  simp only [law,tag]
  split
  · exact p.tested_contact (L.role x) false
  rfl

theorem Regular.laws [Fintype V] {d : Draw} {ω : ℝ} {s : Finset (Edge V)} {o : ℕ}
    (m : L.Regular d ω s o) :
    (s.toList.map (L.law d.p)).Perm d.p.list := by
  simpa only [List.map_map,Scheme.tags_law] using m.edges.map (Tag.law d.p)

end Layout

end Cut.MixWeight
