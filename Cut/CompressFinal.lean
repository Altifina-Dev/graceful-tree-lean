import Cut.CompressRead

/-!
Compression of a tree with marked sites. Preserve a specified
color class and a two-edge path from the root, and give the
label-independent bound on the number of retained vertices.
-/

namespace Cut.Compress

open G57 List Restore.Signed

variable {V : Type*} [Fintype V] {R : Rooting V} {S B K : Finset V}
    {T : Rooting ↥K} {χ : V → Bool} {off : V → List V} {ls : List (Link V)}
    {ts : Roots V}

theorem Frame.extend (h : Frame R B off ls ts) (r : Reduced R B K T ls)
    (base : R.root ∈ B) (I : ℕ) (a Q : ℤ) (f : ↥K → Anchor)
    (bound : ∀ z, mag (f z).x ≤ I ∧ (4 : ℤ) ∣ (f z).x)
    (high : ∀ z, z.val ∉ B → (f z).high = true ∧ (f z).x ≠ 0)
    (inj : Function.Injective (old f a Q)) :
    Rebuild R K T a Q I (old f a Q) := by
  classical
  let g : V → Anchor := fun z => if hz : z ∈ K then f ⟨z,hz⟩ else placed 0
  have eq (z : ↥K) : g z.val = f z := by simp [g,z.property]
  have ok : Aligned K B g a Q I := by
    constructor
    · intro z hz
      rw [eq ⟨z,hz⟩]
      exact bound _
    · intro z hz e
      rw [eq ⟨z,hz⟩]
      exact high _ e

    · intro x hx y hy e
      unfold old at e
      rw [eq ⟨x,hx⟩,eq ⟨y,hy⟩] at e
      exact congrArg Subtype.val (show (⟨x,hx⟩ : ↥K) = ⟨y,hy⟩ from inj e)
  have read : old f a Q = fun z : ↥K => old g a Q z.val := by
    funext z
    simp [old,eq]
  rw [read]
  exact h.rebuild r base ok

theorem compress : Principle (V := V) := by
  classical
  intro R S χ col root other
  obtain ⟨A,h⟩ := spine R root
  obtain ⟨w,hw,x,hx,nw,pw,px⟩ := h.initial col other
  let B := insert w (insert x S)
  have incl : S ⊆ B := fun _ hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have sub : B ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨hw,Finset.insert_subset_iff.mpr ⟨hx,h.sites⟩⟩
  have wb : w ∈ B := Finset.mem_insert_self ..
  have xb : x ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  obtain ⟨ls,b,le⟩ := h.compress incl sub
  obtain ⟨off,us,ts,m,lim⟩ := make_frame b h
  obtain ⟨K,T,r,c⟩ := m.reduce (incl root) col
  let w' : ↥K := ⟨w,r.keep wb⟩
  let x' : ↥K := ⟨x,r.keep xb⟩

  have first : T.parent w' = T.root := Subtype.ext ((r.direct w' wb).trans (pw.trans r.root.symm))
  have second : T.parent x' = w' := Subtype.ext ((r.direct x' xb).trans px)
  have wne : w' ≠ T.root := fun e => nw ((congrArg Subtype.val e).trans r.root)
  have xne : x' ≠ T.root := by
    intro e
    rw [e,T.fixed] at second
    exact wne second.symm
  have xw : x' ≠ w' := fun e => wne (second.symm.trans ((congrArg T.parent e).trans first))
  refine ⟨K,T,w',x',fun _ hz => r.keep (incl hz),?_,r.root,first,second,⟨wne,xw,xne⟩,c,?_⟩
  · have size : B.card ≤ S.card + 2 :=
      (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) 1)
    have pos := Finset.card_pos.mpr (show S.Nonempty from ⟨_,root⟩)
    rw [r.count]
    omega
  · intro I a Q f bound high inj
    apply m.extend r (incl root) I a Q f bound _ inj
    intro z hz
    exact high z (fun he => hz (incl he)) (fun e => hz (e.symm ▸ xb))

#print axioms compress

end Cut.Compress
