import Cut.MixOpenTraversal

/-!
Charge edges incident to a traded vertex to its role. All of
them point away from that vertex, so their two counts are
the exact degree and contact data of its exchange.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

def p : Scheme where
  T := a.kind
  unchanged := (a.s.filter (fun g => a.L.tag g = .paired none)).card
  oldContacts := (a.s.filter (fun g => a.L.tag g = .contact none)).card
  s := (a.s.filter (fun g => a.L.tag g = .separate)).card
  n := l
  t := l
  u := l
  v := l

theorem counts_eq (q : Role) : a.p.count q = l := by
  rcases q with ⟨_|_,_|_⟩ <;> rfl

def atRole (q : Role) (i : Fin l) : ↥m := ⟨_,(a.trade.valid (q,i)).mem⟩

theorem members (q : Role) :
    (univ.filter (fun x => a.L.role x = some q)).card = l := by
  have same : univ.filter (fun x => a.L.role x = some q) = univ.image (a.atRole q) := by
    ext x
    rw [mem_filter,and_iff_right (mem_univ _),mem_image]
    constructor
    · intro h
      obtain ⟨i,e⟩ := a.decode h
      exact ⟨i,mem_univ _,Subtype.ext e⟩
    rintro ⟨i,_,rfl⟩
    exact a.at_v (q,i)
  have inj : Function.Injective (a.atRole q) :=
    fun _ _ e => (Prod.mk.inj (a.trade.inj (congrArg Subtype.val e))).2
  rw [same,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem mobile_count (x : ↥m) (q : Role) (h : a.L.role x = some q) :
    (a.s.filter (fun g => g.left = x ∧ g.isContact = false)).card =
    (MixWeight.verticesAt a.s x).card := by
  have same : a.s.filter (fun g => g.left = x ∧ g.isContact = false) =
      (MixWeight.verticesAt a.s x).image (Edge.mobile x) := by
    ext e
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hit,eq,f⟩
      cases e with
      | contact => contradiction
      | mobile y z =>
        change y = x at eq
        subst y
        exact ⟨z,mem_filter.mpr ⟨mem_univ _,.inl hit⟩,rfl⟩
    rintro ⟨z,hz,rfl⟩
    have e : MixWeight.nextTo a.s x z := (mem_filter.mp hz).2
    refine ⟨e.resolve_right ?_,rfl,rfl⟩
    intro m
    have k := ((a.mobile _ _).mp m).2.1
    rw [h] at k
    contradiction
  rw [same,card_image_of_injective _ (fun _ _ e => (Edge.mobile.inj e).2)]

theorem contact_count (x : ↥m) :
    (a.s.filter (fun g => g.left = x ∧ g.isContact = true)).card =
      (MixWeight.contactsAt a.s x).card := by
  have same : a.s.filter (fun g => g.left = x ∧ g.isContact = true) =
      (MixWeight.contactsAt a.s x).image (Edge.contact x) := by
    ext e
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hit,eq,f⟩
      cases e with
      | mobile => contradiction
      | contact y z =>
        change y = x at eq
        subst y
        exact ⟨z,MixWeight.mem_contactsAt.mpr hit,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨MixWeight.mem_contactsAt.mp hz,rfl,rfl⟩
  rw [same,card_image_of_injective _ (fun _ _ e => (Edge.contact.inj e).2)]

theorem counts (lab : Set.InjOn F.p F.P) : a.L.Counts a.p a.s := by
  refine ⟨fun q => (a.members q).trans (a.counts_eq q).symm,?_,rfl,rfl,rfl⟩
  intro x q h c
  have cmp := a.exchange lab x q h
  have spec : roleType a.kind q = ((a.p.deal q.1).degree q.2,(a.p.deal q.1).touches q.2) :=
    role_eq a.p q
  rw [spec] at cmp
  cases c
  · exact (a.mobile_count x q h).trans cmp.2
  exact (a.contact_count x).trans cmp.1

theorem free : ∃ A : Finset ↥m, l ≤ A.card ∧
    ∀ x ∈ A, ∀ b, Edge.contact x b ∉ a.s := by
  refine ⟨_,(a.members (false,false)).ge,?_⟩
  intro x hx b hit
  obtain ⟨y,m,e,_⟩ := (a.touch _ _).mp hit
  have eq := (a.candidate x (false,false) (mem_filter.mp hx).2).contact.mp ⟨y,m,e⟩
  rw [role_free] at eq
  contradiction

end Pattern

#print axioms Pattern.counts
#print axioms Pattern.free

end
end Cut.MixOpen
