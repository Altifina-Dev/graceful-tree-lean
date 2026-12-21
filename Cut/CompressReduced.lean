import Cut.CompressFrame

/-!
The bottom vertices of the links form the vertex set of a
rooted tree. The top vertices give its parent map.
-/

namespace Cut.Compress

open G57 List

variable {V : Type*}

def ends (l : Link V) := (l.bot,l.top)

structure Reduced (R : Rooting V) (B : Finset V) (K : Finset V) (T : Rooting ↥K)
    (ls : List (Link V)) : Prop where
  keep : B ⊆ K
  root : T.root.val = R.root
  direct : ∀ z : ↥K, z.val ∈ B → (T.parent z).val = R.parent z.val
  table : (ls.map ends).Perm (Finset.univ.toList.map (fun x : ↥K => (x.val,(T.parent x).val)))

variable {R : Rooting V} {A S B K : Finset V} {off : V → List V} {ls : List (Link V)}
    {ts : Roots V} {T : Rooting ↥K} {χ : V → Bool}

theorem Reduced.keys (r : Reduced R B K T ls) :
    (ls.map Link.bot).Perm (Finset.univ.toList.map (fun z : ↥K => z.val)) := by
  simpa only [map_map,Function.comp_def,ends] using r.table.map Prod.fst

theorem Reduced.count (r : Reduced R B K T ls) : K.card = ls.length := by
  simpa using r.keys.symm.length_eq

theorem Reduced.in_base (r : Reduced R B K T ls) {l} (hl : l ∈ ls) :
    l.bot ∈ K ∧ l.top ∈ K := by
  obtain ⟨x,_,e⟩ := mem_map.mp (r.table.subset (mem_map_of_mem hl))
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact ⟨a ▸ x.property,b ▸ (T.parent x).property⟩

namespace Frame

variable [Fintype V] (f : Frame R B off ls ts)

theorem no_root (h : Frame R B off ls ts) (r : R.root ∈ B) {l} (hl : l ∈ ls) :
    R.root ∉ l.via := by
  have nd := h.cover.symm.nodup (Finset.nodup_toList _)
  intro hm
  have mem : R.root ∈ missing off ls ts :=
    mem_append_left _ (mem_flatMap.mpr ⟨l,hl,mem_append_left _ hm⟩)
  exact (nodup_append.mp nd).2.2 _ (h.keep _ r) _ mem rfl

theorem reduce (h : Frame R B off ls ts) (r : R.root ∈ B) (col : Proper R χ) :
    ∃ (K : Finset V) (T : Rooting ↥K), Reduced R B K T ls ∧ Proper T (fun x => χ x.val) := by
  classical
  let K := (ls.map Link.bot).toFinset
  have incl (x : V) : x ∈ K ↔ x ∈ ls.map Link.bot := mem_toFinset
  have keep : B ⊆ K := fun _ hx => (incl _).mpr (h.keep _ hx)
  let u : ↥K := ⟨R.root,keep r⟩
  have read (x : ↥K) : ∃ l ∈ ls, l.bot = x.val :=
    mem_map.mp ((incl _).mp x.property)
  choose get hit bot using read
  let p : ↥K → ↥K := fun x => ⟨(get x).top,(incl _).mpr (h.closed _ (hit x))⟩
  have direct (x : ↥K) (hx : x.val ∈ B) : (p x).val = R.parent x.val := by
    have e := h.safe _ (hit x)
    have nil : (get x).via = [] := by
      by_contra hn
      exact (e.2.2 hn).2 (by rw [bot]; exact hx)

    have a := e.1
    rw [Link.route,nil,bot] at a
    exact a.1.symm
  have fall (x : ↥K) (ne : x ≠ u) : R.depth (p x).val < R.depth x.val := by
    have neq : (get x).bot ≠ R.root := fun he => ne (Subtype.ext ((bot _).symm.trans he))
    exact Link.lower (h.safe _ (hit x)) neq |>.trans_le (le_of_eq (congrArg R.depth (bot x)))
  let T : Rooting ↥K := ⟨u,p,fun x => R.depth x.val,
    Subtype.ext ((direct u r).trans R.fixed),fall⟩
  refine ⟨K,T,⟨keep,rfl,direct,?_⟩,?_⟩
  · have nd := (nodup_append.mp (h.cover.symm.nodup (Finset.nodup_toList _))).1
    have pm : ls.Perm (Finset.univ.toList.map get) := by
      have inj : Function.Injective get := by
        intro x y he
        apply Subtype.ext
        rw [← bot x,← bot y,he]
      apply (perm_ext_iff_of_nodup (Nodup.of_map _ nd)
        ((Finset.nodup_toList _).map inj)).mpr
      intro l
      rw [mem_map]
      constructor
      · intro hl
        let x : ↥K := ⟨l.bot,(incl _).mpr (mem_map_of_mem hl)⟩
        exact ⟨x,by simp,inj_on_of_nodup_map nd (hit x) hl (bot x)⟩
      · rintro ⟨x,_,rfl⟩
        exact hit _
    apply (pm.map ends).trans
    rw [map_map]
    exact Perm.of_eq (map_congr_left (fun x _ => Prod.ext (bot x) rfl))

  · intro x ne
    have out : R.root ∉ (get x).route := by
      rw [Link.route,mem_cons,bot]
      exact not_or.mpr ⟨fun e => ne (Subtype.ext e.symm),h.no_root r (hit x)⟩
    have e := Link.flip (h.safe _ (hit x)) col out
    rw [bot] at e
    exact e

#print axioms reduce

end Frame
end Cut.Compress
