import Cut.RootDeck

/-!
Select a distinct debt for each block. A starting vertex excludes
at most one debt. The earliest block can take any debt, so it
receives the one left over.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*} {rs xs : Rows V} {ds : List ℕ}

def Assigned (rs : Rows V) : List (Block V) → List ℕ → Prop
  | [], [] => True
  | w::ws, d::ds => (w.start,d) ∉ rs ∧ Assigned rs ws ds
  | _, _ => False

theorem Assigned.extend {ws : List (Block V)} (a : Assigned rs ws ds)
    (miss : ∀ i ∈ ds, i ∉ values xs) : Assigned (xs ++ rs) ws ds := by
  induction ws generalizing ds with
  | nil => cases ds <;> exact a
  | cons w ws ih =>
    cases ds with
    | nil => exact a
    | cons d ds =>
      obtain ⟨m,l⟩ := forall_mem_cons.mp miss
      refine ⟨?_,ih a.2 l⟩
      intro hx
      rcases mem_append.mp hx with hx | hx
      · exact m (mem_map_of_mem hx)
      · exact a.1 hx

theorem allocate_aux (ws : List (Block V)) {f : V → ℕ} (hf : fits rs f)
    (nd : ds.Nodup) (size : ds.length = ws.length+1) :
    ∃ d es, ds.Perm (d::es) ∧ Assigned rs ws es := by
  induction ws generalizing ds with
  | nil =>
    rcases ds with _ | ⟨d,_ | ⟨i,is⟩⟩ <;> simp at size
    exact ⟨d,[],Perm.refl _,trivial⟩
  | cons w ws ih =>
    rcases ds with _ | ⟨x,_ | ⟨y,zs⟩⟩
    · simp at size
    · simp at size

    have pick : ∃ d es, (x::y::zs).Perm (d::es) ∧ (w.start,d) ∉ rs := by
      by_cases hx : (w.start,x) ∈ rs
      · refine ⟨y,x::zs,Perm.swap ..,?_⟩
        intro hy
        have eq := (hf.at_key hx).symm.trans (hf.at_key hy)
        exact (nodup_cons.mp nd).1 (mem_cons.mpr (Or.inl eq))
      · exact ⟨x,y::zs,Perm.refl _,hx⟩
    obtain ⟨d,es,pm,no⟩ := pick
    obtain ⟨z,vs,pe,asn⟩ := ih (nodup_cons.mp (pm.nodup nd)).2 (by
      rw [pm.length_eq,length_cons,length_cons] at size
      omega)
    exact ⟨z,d::vs,pm.trans ((pe.cons d).trans (Perm.swap ..)),no,asn⟩

namespace Scaffold

variable {S : Scaffold V} {R : Rooting V} {a : V → Forest V} {s : ℕ}

theorem Deck.allocate (b : S.Deck R a s rs xs ds) (v : S.Valid R) :
    ds ⊆ values rs ∧ ∃ es, ds.Perm es ∧ Assigned rs S.blocks es := by
  classical
  have nd := (nodup_append.mp (S.deck_core.nodup v.outline.nd)).1
  obtain ⟨f,hf⟩ := exists_fit (b.vertices.symm.nodup nd)
  have out : R.root ∉ keys rs := fun hm =>
    v.outline.exclude (S.deck_core.symm.subset (mem_append_left _ (b.vertices.subset hm)))
  let g := Function.update f R.root 0
  have hg : fits rs g := by
    intro z hz
    have ne : z.1 ≠ R.root := fun he => out (mem_map.mpr ⟨z,hz,he⟩)
    rw [show g z.1 = f z.1 from Function.update_of_ne ne ..]
    exact hf z hz

  have cost := b.cost g (Function.update_self ..) hg
  have one := (nodup_append.mp (cost.nodup b.issued.free)).1
  obtain ⟨d,es,pm,e⟩ := allocate_aux S.after hf one b.count
  refine ⟨fun _ h => cost.symm.subset (mem_append_left _ h),d::es,pm,?_,e⟩
  rw [v.firstStart]
  intro hx
  obtain ⟨i,hi,hl⟩ := b.roof
  have eq := (hf.at_key hx).symm.trans (hf.at_key hi)
  have := b.small d (pm.symm.subset mem_cons_self)
  omega

#print axioms Deck.allocate

end Scaffold
end Cut.Root
