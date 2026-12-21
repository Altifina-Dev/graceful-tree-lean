import Cut.ManyBasis
import Cut.ManyLow

/-! Each designated magnitude e is assigned its own two smaller
magnitudes. Reserving all signed cyclic rotations gives the same
symmetric set of reserved high digits in each column. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

def Symm (A : Finset ℤ) := ∀ x, x ∈ A → -x ∈ A

def Covers (L : List Row) (A : Finset ℤ) :=
  ∀ c x, x ∈ A ↔ x ∈ L.map (col c)

def Uses (L : List Row) (x : ℤ) :=
  ∀ c, ∃ u ∈ L, col c u = x ∧ ∀ j, |col j u| ≤ |x|

structure Stock (b : ℕ) (E : Finset ℤ) (A : Finset ℤ) (L : List Row) : Prop where
  good : Partial b L
  cover : Covers L A
  size : A.card ≤ 6*E.card
  symmetric : Symm A
  supply : ∀ e ∈ E, Uses L e ∧ Uses L (-e)

def orbit (e u v : ℤ) : List Row :=
  [⟨-e,u,v⟩,⟨v,-e,u⟩,⟨u,v,-e⟩,⟨e,-u,-v⟩,⟨-v,e,-u⟩,⟨-u,-v,e⟩]

def marks (e u v : ℤ) : Finset ℤ := {e,u,v,-e,-u,-v}

theorem fresh (E A : Finset ℤ) {e : ℤ} (space : 20*(E.card:ℤ)+10 ≤ e)
    (small : A.card ≤ 6*E.card) :
    ∃ u v, 0 < u ∧ 0 < v ∧ u ≠ v ∧ u+v = e ∧ u ∉ E ∧ u ∉ A ∧ v ∉ E ∧ v ∉ A := by
  let B := E ∪ A
  let C := insert (e/2) (B ∪ B.image (e - ·))
  have cap : C.card < (Icc 1 (e-1)).card := by
    have a := (card_union_le B (B.image (e - ·))).trans (Nat.add_le_add le_rfl card_image_le)
    have h := card_union_le E A
    have g : C.card ≤ (B ∪ B.image (e - ·)).card + 1 := card_insert_le _ _
    rw [Int.card_Icc]
    unfold B at *
    omega
  obtain ⟨u,hu,free⟩ := exists_mem_notMem_of_card_lt_card cap
  obtain ⟨ne,h⟩ := not_or.mp (mt mem_insert.mpr free)
  obtain ⟨x,y⟩ := not_or.mp (mt mem_union.mpr h)
  have z : e-u ∉ B := fun he => y (mem_image.mpr ⟨e-u,he,by omega⟩)
  rw [mem_Icc] at hu
  exact ⟨u,e-u,by omega,by omega,by omega,by omega,
    fun a => x (mem_union_left _ a),fun a => x (mem_union_right _ a),
    fun a => z (mem_union_left _ a),fun a => z (mem_union_right _ a)⟩

theorem single {b : ℕ} {e u v : ℤ} (lo : 0 < u) (hi : 0 < v) (ne : u ≠ v)
    (eq : u+v = e) (bd : e ≤ b) : Stock b {e} (marks e u v) (orbit e u v) := by
  have h (a : Row) (ha : a ∈ orbit e u v) :
      a.Balanced ∧ ∀ c, |col c a| ≤ e := by
    simp only [orbit,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by unfold Row.Balanced; dsimp; omega,?_⟩ <;>
      intro c <;> rcases col_cases c with rfl | rfl | rfl <;>
      simp only [col,abs_le] <;> omega
  have uses (x : ℤ) (hx : x = e ∨ x = -e) : Uses (orbit e u v) x := by
    intro c
    have mem : x ∈ (orbit e u v).map (col c) := by
      rcases col_cases c with rfl | rfl | rfl <;> simp [orbit,col] <;> tauto
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    exact ⟨a,ha,eq,fun j => ((h a ha).2 j).trans (by rw [abs_eq_max_neg]; omega)⟩
  refine ⟨⟨?_,fun a ha => ⟨(h a ha).1,fun c => mem_band.mpr (((h a ha).2 c).trans bd)⟩⟩,
    ?_,?_,?_,?_⟩
  · intro c
    rcases col_cases c with rfl | rfl | rfl <;> simp [orbit,col] <;> omega
  · intro c x
    rcases col_cases c with rfl | rfl | rfl <;> simp [orbit,col,marks] <;> tauto
  · have sub : marks e u v ⊆ [e,u,v,-e,-u,-v].toFinset := by simp [marks]
    rw [card_singleton]
    exact (card_le_card sub).trans (List.toFinset_card_le _)
  · intro x hx
    simp [marks] at hx ⊢
    omega
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨uses _ (.inl rfl),uses _ (.inr rfl)⟩

theorem partial_join {r : ℕ} {L T : List Row} (a : Partial r L) (b : Partial r T)
    (sep : ∀ i x, x ∈ L.map (col i) → x ∈ T.map (col i) → False) :
    Partial r (L++T) := by
  refine ⟨?_,fun u hu => (List.mem_append.mp hu).elim (a.2 u) (b.2 u)⟩
  intro i
  rw [List.map_append]
  exact (a.1 i).append (b.1 i) (fun {_} hx hy => sep i _ hx hy)

theorem uses_mono {L T : List Row} {x : ℤ} (a : Uses L x) (h : L ⊆ T) : Uses T x := by
  intro c
  obtain ⟨u,hu,rest⟩ := a c
  exact ⟨u,h hu,rest⟩

theorem stock {b h : ℕ} {E : Finset ℤ} (basis : Basis b h E) :
    ∃ A L, Stock b E A L := by
  suffices place : ∀ S : Finset ℤ, S ⊆ E →
      ∃ A L, Stock b S A L ∧ ∀ x ∈ E, x ∈ A → x ∈ S by
    obtain ⟨A,L,g,_⟩ := place E Subset.rfl
    exact ⟨A,L,g⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨∅,[],⟨⟨fun _ => by simp,by simp⟩,by simp [Covers],
      by simp,by simp [Symm],by simp⟩,by simp⟩
  | @insert e S ne ih =>
    intro sub
    have mem := sub (mem_insert_self _ _)
    have sub' : S ⊆ E := (subset_insert _ _).trans sub
    obtain ⟨A,L,g,free⟩ := ih sub'
    obtain ⟨large,bd⟩ := basis.1 _ mem
    obtain ⟨u,v,lu,lv,uv,sum,ue,ua,ve,va⟩ :=
      fresh E A large (g.size.trans (Nat.mul_le_mul_left _ (card_le_card sub')))
    have unit := single lu lv uv sum bd
    have ea : e ∉ A := fun h => ne (free e mem h)
    have sep (x : ℤ) (hx : x ∈ marks e u v) (ha : x ∈ A) : False := by
      have neg := g.symmetric x ha
      simp only [marks,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [neg_neg] at neg) <;> contradiction
    refine ⟨marks e u v ∪ A,orbit e u v ++ L,⟨partial_join unit.good g.good
      (fun i x hx hy => sep x ((unit.cover i x).mpr hx) ((g.cover i x).mpr hy)),?_,?_,?_,?_⟩,?_⟩
    · intro c x
      rw [mem_union,List.map_append,List.mem_append,unit.cover c x,g.cover c x]
    · have h := unit.size
      rw [card_singleton] at h
      rw [card_insert_of_notMem ne]
      exact (card_union_le _ _).trans ((Nat.add_le_add h g.size).trans (by omega))
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ (unit.symmetric _ hx)
      exact mem_union_right _ (g.symmetric _ hx)
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · obtain ⟨p,q⟩ := unit.supply _ (mem_singleton_self _)
        exact ⟨uses_mono p (List.subset_append_left ..),uses_mono q (List.subset_append_left ..)⟩
      obtain ⟨p,q⟩ := g.supply x hx
      exact ⟨uses_mono p (List.subset_append_right ..),uses_mono q (List.subset_append_right ..)⟩
    · intro x hx hm
      rcases mem_union.mp hm with hm | hm
      · have := (basis.1 x hx).1
        simp only [marks,mem_insert,mem_singleton] at hm
        rw [mem_insert]
        have n : x ≠ u := fun h => ue (h ▸ hx)
        have m : x ≠ v := fun h => ve (h ▸ hx)
        omega
      exact mem_insert_of_mem (free x hx hm)

#print axioms stock
#print axioms single

end
end Cut.Many
