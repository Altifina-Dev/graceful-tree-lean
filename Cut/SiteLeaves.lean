import Cut.SiteInteger

/-!
A bijection from the restored edges together with the remaining
leaves onto an interval gives the permutation needed for a column.
-/

namespace Cut.Piles

open G57 Finset List Restore.Signed

variable {V U : Type*} [Fintype U] {L : List V} {a b : ℤ}

theorem split_interval (nd : L.Nodup)
    (e : {v // v ∈ L} ⊕ U ≃ Set.Icc a b) (f : V → ℤ) (g : U → ℤ)
    (left : ∀ v : {v // v ∈ L}, f v.val = (e (.inl v)).val)
    (right : ∀ u, g u = (e (.inr u)).val) :
    (L.map f ++ univ.toList.map g).Perm (Icc a b).toList := by
  have one : (L.map f).Nodup := by
    refine nd.map_on ?_
    intro x hx y hy eq
    rw [left ⟨x,hx⟩,left ⟨y,hy⟩] at eq
    exact congrArg Subtype.val (Sum.inl.inj (e.injective (Subtype.ext eq)))
  have two : Function.Injective g := by
    intro x y he
    rw [right,right] at he
    exact Sum.inr.inj (e.injective (Subtype.ext he))
  have clean : (L.map f ++ univ.toList.map g).Nodup := by
    refine nodup_append.mpr ⟨one,(nodup_toList _).map two,?_⟩
    intro x hx y hy same
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    rw [left ⟨i,hi⟩,right] at same
    exact Sum.inl_ne_inr (e.injective (Subtype.ext same))
  apply (perm_ext_iff_of_nodup clean (nodup_toList _)).mpr
  intro z
  rw [mem_toList,mem_Icc,List.mem_append]
  constructor
  · intro h
    rcases h with hx|hy
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      rw [left ⟨i,hi⟩]
      exact (e (.inl ⟨i,hi⟩)).property
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    rw [right]
    exact (e (.inr j)).property
  intro h
  obtain ⟨v,hv⟩ := e.surjective ⟨z,h⟩
  cases v with
  | inl v =>
    exact .inl (List.mem_map.mpr ⟨v.val,v.property,
      (left v).trans (congrArg Subtype.val hv)⟩)
  | inr u =>
    exact .inr (List.mem_map.mpr ⟨u,by simp,(right u).trans (congrArg Subtype.val hv)⟩)

open Hall

theorem leaf_rows {es : List Edge} {a Q : ℤ} {I : ℕ} {hi : U → Bool} {off : U → ℤ}
    (nd : es.Nodup) (fill : Complete es a Q I hi off) :
    ∃ ys : List Payment,
      ys.map Prod.fst = univ.toList.map (fun v => Placement.parent a Q (hi v) (off v)) ∧
      (es.map (Edge.atLabel a Q) ++ ys.map Prod.snd).Perm
        (Icc (a + I) (a + Q - I)).toList ∧
      (es.map (Edge.length a Q) ++ ys.map fee).Perm
        (Icc (I : ℤ) (Q - I)).toList := by
  obtain ⟨lab,len,one,real⟩ := fill
  let row (v : U) : Payment :=
    (Placement.parent a Q (hi v) (off v),(lab (.inr v)).val)
  refine ⟨univ.toList.map row,by rw [List.map_map]; rfl,?_,?_⟩
  · rw [List.map_map]
    exact split_interval nd lab _ _ (fun e => (one e).symm) (fun _ => rfl)
  rw [List.map_map]
  apply split_interval nd len _ _ _ (fun u => real (.inr u))
  intro e
  have he := real (.inl e)
  rw [one e] at he
  exact he

end Cut.Piles
