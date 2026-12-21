import Cut.MixRepairSigns

/-!
Physical count and parity conditions. In a path, internal labels
contribute twice to the parity sum, so only the anchor ends enter.
The conditions are additive and can be canceled across whole rows.
-/

namespace Cut.MixRepair
open Rotation List

abbrev Ends := ℤ × ℤ

def Asset.anchors : Asset → List Ends
  | anchor a b => [(a,b)]
  | _ => []

def Asset.supplied : Asset → List ℤ
  | label x => [x]
  | _ => []

def Asset.bit (path : Bool) : Asset → ℤ
  | anchor a b => if path then a+b else a
  | label x => if path then 0 else x
  | length d => d

def anchors (xs : List Asset) := xs.flatMap Asset.anchors
def supplied (xs : List Asset) := xs.flatMap Asset.supplied
def fees (xs : List Asset) := xs.flatMap Asset.lengths
def bitSum (path : Bool) (xs : List Asset) := (xs.map (Asset.bit path)).sum

def arity (path : Bool) : ℕ := if path then 2 else 1
def steps (path : Bool) : ℕ := if path then 3 else 1

structure Law (path : Bool) (xs : List Asset) : Prop where
  labels : (supplied xs).length = arity path * (anchors xs).length
  lengths : (fees xs).length = steps path * (anchors xs).length
  parity : bitSum path xs % 2 = 0

def assets (as : List Ends) (ps ds : List ℤ) : List Asset :=
  as.map (fun a => .anchor a.1 a.2) ++ ps.map Asset.label ++ ds.map Asset.length

variable {path : Bool} {xs ys : List Asset}

theorem partition_assets (xs : List Asset) :
    xs.Perm (assets (anchors xs) (supplied xs) (fees xs)) := by
  induction xs with
  | nil => exact Perm.refl _
  | cons a xs ih =>
    refine (ih.cons a).trans ?_
    cases a <;> simp only [assets,anchors,supplied,fees,flatMap_cons,Asset.anchors,
      Asset.supplied,Asset.lengths,nil_append,map_cons,cons_append]
    · exact Perm.refl _
    · exact perm_middle.symm.append_right _
    · exact perm_middle.symm

theorem anchors_assets (as : List Ends) (ps ds : List ℤ) :
    anchors (assets as ps ds) = as := by
  simp [anchors,assets,flatMap_map,Asset.anchors]

private theorem flatEmpty {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] :=
  by induction l <;> simp_all

theorem supplied_assets (as : List Ends) (ps ds : List ℤ) :
    supplied (assets as ps ds) = ps := by
  simp [supplied,assets,flatMap_map,Asset.supplied,flatEmpty]

theorem fees_assets (as : List Ends) (ps ds : List ℤ) :
    fees (assets as ps ds) = ds := by
  simp [fees,assets,flatMap_map,Asset.lengths,flatEmpty]

theorem bit_append (path : Bool) (xs ys : List Asset) :
    bitSum path (xs ++ ys) = bitSum path xs+bitSum path ys := by
  simp [bitSum]

theorem Law.empty (path : Bool) : Law path [] := by
  constructor <;> simp [anchors,supplied,fees,bitSum]

theorem Law.perm (h : Law path xs) (p : xs.Perm ys) : Law path ys := by
  have a : (anchors xs).length = (anchors ys).length := (p.flatMap_right _).length_eq
  have b : (supplied xs).length = (supplied ys).length := (p.flatMap_right _).length_eq
  have c : (fees xs).length = (fees ys).length := (p.flatMap_right _).length_eq
  have d : bitSum path xs = bitSum path ys := (p.map _).sum_eq
  exact ⟨by rw [← b,← a,h.labels],by rw [← c,← a,h.lengths],by rw [← d,h.parity]⟩

theorem Law.append (h : Law path xs) (g : Law path ys) : Law path (xs ++ ys) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := g
  constructor <;>
    simp only [anchors,supplied,fees,flatMap_append,length_append,Nat.mul_add,bit_append]
      at a b d e ⊢ <;> omega

theorem Law.cancel (h : Law path (xs ++ ys)) (g : Law path ys) : Law path xs := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,f⟩ := g
  rw [bit_append] at c
  constructor <;>
    simp only [anchors,supplied,fees,flatMap_append,length_append,Nat.mul_add] at a b d e ⊢ <;>
      omega

theorem abs_parity (z : ℤ) : |z|%2 = z%2 := by rw [abs_eq_max_neg]; omega

theorem law_row (path : Bool) (u : Row) : Law path (u.assets path) := by
  cases path <;> constructor <;>
    simp [Row.assets,anchors,supplied,fees,Asset.anchors,Asset.supplied,Asset.lengths,
      bitSum,Asset.bit,arity,steps,abs_eq_max_neg] <;> omega

theorem law_inventory (path : Bool) (rows : List Row) : Law path (inventory path rows) := by
  induction rows with
  | nil => exact Law.empty path
  | cons u us ih =>
    rw [inventory,flatMap_cons]
    exact (law_row _ _).append ih

theorem law_contents (path : Bool) (M : ℤ) (fs : List Pot) :
    Law path ((contents path fs).map (actual path M)) := by
  rw [actual_contents]
  exact law_inventory _ _

#print axioms law_inventory
#print axioms Law.cancel
#print axioms partition_assets

end Cut.MixRepair
