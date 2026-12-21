import Cut.MixOpenWindows

/-!
Count the mobile neighbors and contacts at each vertex by their
original endpoints. At a traded vertex every neighbor is counted.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

theorem contacts (x : ↥m) :
    MixWeight.contactsAt a.s x = (near T.R F.P x.val).image F.p := by
  ext b
  rw [MixWeight.mem_contactsAt,a.touch,meets,mem_image]
  simp only [mem_near,T.based.graph,and_assoc]

theorem contact_card (lab : Set.InjOn F.p F.P) (x : ↥m) :
    (MixWeight.contactsAt a.s x).card = (near T.R F.P x.val).card := by
  rw [a.contacts]
  exact card_image_of_injOn (fun _ m _ n => lab (mem_near.mp m).1 (mem_near.mp n).1)

theorem one (x : ↥m) : (MixWeight.contactsAt a.s x).card ≤ 1 := by
  rw [a.contacts]
  exact card_image_le.trans (a.regular.one x.property)

theorem mixed (x : ↥m) :
    (MixWeight.verticesAt a.s x).image Subtype.val ∪ near T.R F.P x.val =
      near T.R (m ∪ F.P) x.val := by
  ext y
  simp only [mem_union,mem_image,MixWeight.verticesAt,mem_filter,mem_univ,true_and,a.adjacent,
    mem_near,T.based.graph]
  constructor
  · rintro (⟨z,e,rfl⟩|⟨h,e⟩)
    · exact ⟨.inl z.property,e⟩
    exact ⟨.inr h,e⟩
  rintro ⟨h|h,e⟩
  · exact .inl ⟨⟨_,h⟩,e,rfl⟩
  exact .inr ⟨h,e⟩

theorem combined (lab : Set.InjOn F.p F.P) (x : ↥m) :
    (MixWeight.verticesAt a.s x).card + (MixWeight.contactsAt a.s x).card =
      (near T.R (m ∪ F.P) x.val).card := by
  have dis : Disjoint ((MixWeight.verticesAt a.s x).image Subtype.val) (near T.R F.P x.val) := by
    apply disjoint_left.mpr
    intro y hy n
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact disjoint_left.mp a.regular.away z.property (mem_near.mp n).1
  rw [← a.mixed,card_union_of_disjoint dis,a.contact_card lab,
    card_image_of_injective _ Subtype.val_injective]

theorem candidate (x : ↥m) (q : Role) (h : a.L.role x = some q) :
    Candidate F m (roleType a.kind q) x.val := by
  obtain ⟨i,e⟩ := a.decode h
  rw [← e]
  exact a.trade.valid (q,i)

theorem exchange (lab : Set.InjOn F.p F.P) (x : ↥m) (q : Role)
    (h : a.L.role x = some q) :
    (MixWeight.contactsAt a.s x).card = (roleType a.kind q).2.toNat ∧
    (MixWeight.verticesAt a.s x).card = (roleType a.kind q).1 := by
  have c := a.candidate x q h
  have nearall : near T.R (m ∪ F.P) x.val = T.G.neighborFinset x.val := by
    ext y
    rw [mem_near,T.based.graph,SimpleGraph.mem_neighborFinset]
    exact ⟨And.right,fun e => ⟨mem_union.mpr (c.adjacent y e),e⟩⟩
  have paid : (MixWeight.contactsAt a.s x).Nonempty ↔ (roleType a.kind q).2 = true := by
    rw [← c.contact,a.contacts,image_nonempty]
    simp only [Finset.Nonempty,mem_near,T.based.graph]
  have count := a.combined lab x
  rw [nearall,T.G.card_neighborFinset_eq_degree,c.degree] at count
  rw [← card_pos] at paid
  have sm := a.one x
  cases v : (roleType a.kind q).2 <;> simp only [v,Bool.false_eq_true,Bool.toNat_false,
    Bool.toNat_true,iff_false,iff_true] at paid count ⊢ <;> omega

end Pattern

#print axioms Pattern.exchange

end
end Cut.MixOpen
