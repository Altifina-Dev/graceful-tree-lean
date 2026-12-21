import Cut.MixOpenPattern

/-!
Orient each traded edge away from its traded endpoint. If
neither endpoint is traded, orient the edge toward the root.
Contacts are indexed by their actual site labels.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

def points (x y : ↥m) :=
  T.G.Adj x.val y.val ∧ a.L.role y = none ∧
    (a.L.role x ≠ none ∨ T.R.parent x.val = y.val)

def s : Finset (Edge ↥m) :=
  (univ.filter (fun t : ↥m × ↥m => a.points t.1 t.2)).image
      (fun t => Edge.mobile t.1 t.2) ∪
    ((univ ×ˢ F.P).filter (fun t : ↥m × T.V => T.G.Adj t.1.val t.2)).image
      (fun t => Edge.contact t.1 (F.p t.2))

theorem mobile (x y : ↥m) : Edge.mobile x y ∈ a.s ↔ a.points x y := by
  simp [s]

theorem touch (x : ↥m) (b : ℤ) : Edge.contact x b ∈ a.s ↔ meets F x.val b := by
  simp only [s,mem_union,mem_image,mem_filter,mem_product,mem_univ,true_and]
  constructor
  · rintro (⟨_,_,h⟩|⟨⟨z,y⟩,⟨m,e⟩,g⟩)
    · contradiction
    obtain ⟨p,q⟩ := Edge.contact.inj g
    change z = x at p
    subst z
    exact ⟨y,m,e,q⟩
  rintro ⟨y,m,e,q⟩
  exact .inr ⟨(x,y),⟨m,e⟩,congrArg (Edge.contact x) q⟩

theorem orient {x y : ↥m} (e : T.G.Adj x.val y.val) :
    a.points x y ∨ a.points y x := by
  by_cases v : a.L.role x = none
  · by_cases w : a.L.role y = none
    · rcases (T.neighbors.mp e).2 with p|p
      · exact .inl ⟨e,w,.inr p⟩
      exact .inr ⟨e.symm,v,.inr p⟩
    exact .inr ⟨e.symm,v,.inl w⟩
  have sm : a.L.role y = none := by
    cases h : a.L.role x with
    | none => contradiction
    | some q => exact (a.near_trade h e).1
  exact .inl ⟨e,sm,.inl v⟩

theorem adjacent (x y : ↥m) : MixWeight.nextTo a.s x y ↔ T.G.Adj x.val y.val := by
  rw [MixWeight.nextTo,a.mobile,a.mobile]
  exact ⟨fun h => h.elim And.left (fun g => g.1.symm),a.orient⟩

theorem once (x y : ↥m) (h : Edge.mobile x y ∈ a.s) : Edge.mobile y x ∉ a.s := by
  intro k
  obtain ⟨e,sy,p⟩ := (a.mobile _ _).mp h
  obtain ⟨_,sx,q⟩ := (a.mobile _ _).mp k
  have up := p.resolve_left (not_not.mpr sx)
  have dn := q.resolve_left (not_not.mpr sy)
  have xh := T.R.fall _ (T.R.ne_root e.ne up)
  have yh := T.R.fall _ (T.R.ne_root e.ne.symm dn)
  rw [up] at xh
  rw [dn] at yh
  omega

theorem admissible (g) (hg : g ∈ a.s) : a.L.Admissible g := by
  cases g with
  | contact => trivial
  | mobile x y =>
    obtain ⟨e,sy,_⟩ := (a.mobile _ _).mp hg
    refine ⟨fun p => e.ne (congrArg Subtype.val p),
      a.regular.same x.property y.property e,sy,?_⟩
    split
    · exact a.different e
    next ne =>
      cases h : a.L.role x with
      | none => rfl
      | some q => exact (ne (a.near_trade h e).2).elim

end Pattern

#print axioms Pattern.admissible

end
end Cut.MixOpen
