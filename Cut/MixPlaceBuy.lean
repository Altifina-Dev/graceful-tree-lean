import Cut.MixPlaceNeed

/-!
Contacts at the listed sites are paired precisely when the label
is ordinary. For a held vertex the zero-site convention or the
small count of remaining suppliers will control its joint weight.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open scoped Classical
noncomputable section

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    (P : Plan V J C W path)

variable {S : Type*} [Fintype S] {M B : ℕ} (u : S → ℤ)

def buy (i : C) (z : Result V W) (g : Group M B u) :=
  ∃ x ∈ P.block i, Edge.contact x (u g.s) ∈ P.s ∧ P.labelEvent x g.y z

def order (M B : ℕ) (zero : Bool) (i : C) (z : Result V W) :
    MixSelect.Order C M B u :=
  ⟨i,need P M zero i z,univ.filter (buy P u i z)⟩

variable {i : C} {z : Result V W} {g h : Group M B u} {zero : Bool}

theorem mem_buy : g ∈ (order P u M B zero i z).pairs ↔ buy P u i z g := by
  simp [order]

theorem ordinary_fee {x : V} {a : ℤ} (free : ¬P.U.Held z.pending x) :
    billed P zero z (.contact x a) := by
  refine ⟨P.U.not_held_live free,?_⟩
  rintro ⟨_,w,e,m⟩
  obtain ⟨rfl,_⟩ := Edge.contact.inj e
  exact free ((P.first_held _ _).mpr m)

theorem buy_claims (h : buy P u i z g) : g.claims ⊆ need P M zero i z := by
  obtain ⟨x,m,e,a,b⟩ := h
  intro v hv
  rcases mem_insert.mp hv with rfl|e'
  · exact (mem_label P).mpr ⟨x,m,a,b⟩
  rw [mem_singleton.mp e']
  have out := ordinary_fee P (a := u g.s) (zero := zero) a
  exact (mem_fee P).mpr ⟨.contact x (u g.s),P.mem_arcs.mpr ⟨e,P.mem_block.mp m⟩,
    ⟨out.1,congrArg (· - u g.s) b⟩,out.2⟩

theorem pair_eq (same : Function.Injective u) (s : u g.s = u h.s) (e : g.y = h.y) :
    g = h := Subtype.ext (Prod.ext (same s) e)

theorem unique_label (same : Function.Injective u) (ok : P.Screen i z)
    (a : buy P u i z g) (b : buy P u i z h) (e : g.y = h.y) : g = h := by
  obtain ⟨x,m,k,free,val⟩ := a
  obtain ⟨y,n,l,openY,num⟩ := b
  have eq := P.vertex_inj ok m n (P.U.not_held_live free) (P.U.not_held_live openY)
    (val.trans (e.trans num.symm))
  subst y
  exact pair_eq u same ((card_le_one.mp (P.order.contact x))
    _ (mem_contactsAt.mpr k) _ (mem_contactsAt.mpr l)) e

theorem unique_fee (same : Function.Injective u) (ok : P.Screen i z)
    (a : buy P u i z g) (b : buy P u i z h) (e : g.d = h.d) : g = h := by
  obtain ⟨x,m,k,free,val⟩ := a
  obtain ⟨y,n,l,openY,num⟩ := b
  have eq : z.label x - u g.s = z.label y - u h.s := by rw [val,num]; exact e
  have t := P.edge_inj ok (P.mem_arcs.mpr ⟨k,P.mem_block.mp m⟩)
    (P.mem_arcs.mpr ⟨l,P.mem_block.mp n⟩) (P.U.not_held_live free) (P.U.not_held_live openY) eq
  obtain ⟨rfl,s⟩ := Edge.contact.inj t
  exact pair_eq u same s (val.symm.trans num)

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem valid (same : Function.Injective u) (size : P.d.H = M+1) (m : z ∈ P.rows i) :
    (order P u M B zero i z).Valid path := by
  refine ⟨need_legal P size (P.row_legal m),fun _ h => buy_claims P u ((mem_buy P u).mp h),?_⟩
  intro g a h b ne
  have ok := (P.mem_rows.mp m).2
  have left := (mem_buy P u).mp a
  have right := (mem_buy P u).mp b
  have y : g.y ≠ h.y := fun eq => ne (unique_label P u same ok left right eq)
  have d : g.d ≠ h.d := fun eq => ne (unique_fee P u same ok left right eq)
  simp [Group.claims,y.symm,d.symm]

#print axioms valid

end
end Cut.MixPlace
