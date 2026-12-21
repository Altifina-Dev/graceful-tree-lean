import Cut.MixWeightForest

/-! Local degrees and the sizes of the four supplies suffice for
the role and edge inventories. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

theorem count_image {A B : Type*} [BEq B] [LawfulBEq B] [DecidableEq B] (s : Finset A) (f : A → B) (b : B) :
    (s.toList.map f).count b = (s.filter (fun x => f x = b)).card := by
  have eq (l : List A) : (l.map f).count b =
      (l.map (fun x => if f x = b then 1 else 0 : A → ℕ)).sum := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.count_cons,List.sum_cons,ih,beq_iff_eq,
        Nat.add_comm]
  rw [eq,sum_map_toList,card_filter]

variable {V J C : Type*}

def Edge.left : Edge V → V
  | .mobile x _ | .contact x _ => x

def Edge.isContact : Edge V → Bool
  | .mobile _ _ => false
  | .contact _ _ => true

def Scheme.charge (p : Scheme) (q : Role) (c : Bool) :=
  if c then ((p.deal q.1).touches q.2).toNat else (p.deal q.1).degree q.2

def credited (q : Role) (c : Bool) :=
  if c then Tag.contact (some q) else Tag.paired (some q)

namespace Layout
variable [Fintype V] [DecidableEq V] (L : Layout V J C) (p : Scheme) (s : Finset (Edge V))

def others := #{x | L.role x = none}

structure Counts : Prop where
  supply : ∀ q : Role, #{x | L.role x = some q} = p.count q
  degree : ∀ (x : V) (q : Role), L.role x = some q → ∀ c : Bool,
    #{e ∈ s | e.left = x ∧ e.isContact = c} = p.charge q c
  paired : #{e ∈ s | L.tag e = .paired none} = p.unchanged
  contact : #{e ∈ s | L.tag e = .contact none} = p.oldContacts
  separate : #{e ∈ s | L.tag e = .separate} = p.s

omit [Fintype V] [DecidableEq V] in
theorem credited_iff {e : Edge V} (a : L.Admissible e) (q : Role) (c : Bool) :
    L.tag e = credited q c ↔ L.role e.left = some q ∧ e.isContact = c := by
  cases e with
  | contact x y => cases c <;> simp [tag,credited,Edge.left,Edge.isContact]
  | mobile x y =>
    by_cases h : L.seed x = L.seed y
    · cases c <;> simp [tag,h,credited,Edge.left,Edge.isContact]
    have no : L.role x = none := by simpa only [if_neg h] using a.2.2.2
    cases c <;> simp [tag,h,credited,Edge.left,Edge.isContact,no]

theorem credits (m : L.Counts p s) (a : ∀ e ∈ s, L.Admissible e) (q : Role) (c : Bool) :
    #{e ∈ s | L.tag e = credited q c} = p.count q * p.charge q c := by
  let t := univ.filter (fun x => L.role x = some q)
  let f := s.filter (fun e => L.tag e = credited q c)
  have incl : Set.MapsTo Edge.left (↑f : Set (Edge V)) (↑t : Set V) := by
    intro e he
    obtain ⟨hs,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,((L.credited_iff (a _ hs) q c).mp h).1⟩
  have eq (x : V) (hx : x ∈ t) :
      #{e ∈ f | e.left = x} = p.charge q c := by
    have r := (mem_filter.mp hx).2
    rw [← m.degree x q r c]
    apply congrArg Finset.card
    ext e
    simp only [f,mem_filter]
    constructor
    · rintro ⟨⟨hs,h⟩,k⟩
      exact ⟨hs,k,((L.credited_iff (a _ hs) q c).mp h).2⟩
    rintro ⟨hs,k,h⟩
    exact ⟨⟨hs,(L.credited_iff (a _ hs) q c).mpr ⟨k.symm ▸ r,h⟩⟩,k⟩
  rw [card_eq_sum_card_fiberwise incl,sum_congr rfl eq,sum_const,smul_eq_mul]
  exact congrArg (· * _) (m.supply q)

theorem vertices_perm (m : L.Counts p s) :
    ((univ : Finset V).toList.map L.role).Perm (p.roles L.others) := by
  apply List.perm_iff_count.mpr
  intro q
  rw [count_image]
  cases q with
  | none => simp [List.count_replicate,Scheme.roles,others]
  | some q =>
    rw [m.supply]
    rcases q with ⟨_|_,_|_⟩ <;> simp [List.count_replicate,Scheme.roles,Scheme.count]

theorem tags_perm (m : L.Counts p s) (a : ∀ e ∈ s, L.Admissible e) :
    (s.toList.map L.tag).Perm p.tags := by
  apply List.perm_iff_count.mpr
  intro q
  rw [count_image]
  have cre (b : Role) (c : Bool) :
      #{e ∈ s | L.tag e = credited b c} = p.tags.count (credited b c) := by
    rw [L.credits p s m a]
    rcases b with ⟨_|_,_|_⟩ <;> cases c <;>
      simp [List.count_replicate,Scheme.tags,Scheme.tagBatch,credited,Scheme.charge]
  cases q with
  | separate => simp [m.separate,List.count_replicate,Scheme.tags,Scheme.tagBatch]
  | paired q =>
    cases q with
    | none => simp [m.paired,List.count_replicate,Scheme.tags,Scheme.tagBatch]
    | some q => exact cre q false
  | contact q =>
    cases q with
    | none => simp [m.contact,List.count_replicate,Scheme.tags,Scheme.tagBatch]
    | some q => exact cre q true

theorem regular_of_counts (d : Draw) (ω : ℝ) (m : L.Counts d.p s)
    (a : ∀ e ∈ s, L.Admissible e) (b : ∀ e ∈ s, Near d.R ω e) :
    L.Regular d ω s L.others :=
  ⟨a,b,L.tags_perm d.p s m a,L.vertices_perm d.p s m⟩

#print axioms regular_of_counts
end Layout

end Cut.MixWeight
