import Cut.RootStart

/-!
Pass from weight order to tree order, add the other children of
the root, and collect exactly the unpaid duties of the connectors.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*}

theorem flat_split {α β : Type*} (ws : List α) {f g h : α → List β}
    (eq : ∀ w, f w = g w ++ h w) :
    (ws.flatMap f).Perm (ws.flatMap g ++ ws.flatMap h) := by
  classical
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [flatMap_cons,flatMap_cons,flatMap_cons,eq]
    apply (ih.append_left _).trans
    rw [perm_iff_count]
    intro i
    simp only [count_append]
    omega

namespace Scaffold

def deck (S : Scaffold V) := S.opening ++ S.blocks.flatMap Block.back
def paid (S : Scaffold V) := S.opening ++ S.blocks.flatMap Block.tail

theorem deck_core (S : Scaffold V) : S.core.Perm (S.deck ++ S.blocks.flatMap Block.pre) := by
  rw [core,deck,append_assoc]
  exact ((flat_split S.blocks (fun _ => rfl)).trans perm_append_comm).append_left _

theorem paid_core (S : Scaffold V) : S.core.Perm (S.paid ++ S.blocks.flatMap Block.runway) := by
  rw [core,paid,append_assoc]
  exact ((flat_split S.blocks Block.group).trans perm_append_comm).append_left _

structure Deck (S : Scaffold V) (R : Rooting V) (a : V → Forest V) (s : ℕ)
    (rs xs : Rows V) (ds : List ℕ) : Prop where
  issued : Issued R.parent a (factor*s) rs xs
  vertices : (keys rs).Perm S.deck
  completed : ∀ w ∈ S.blocks, tall (factor*s) rs w
  roof : ∃ h, (S.top,h) ∈ rs ∧ 3*(factor*s) ≤ h

  count : ds.length = S.blocks.length
  small : ∀ d ∈ ds, d < 3*(factor*s)
  cost : ∀ f, f R.root = 0 → fits rs f →
    (values rs).Perm (ds ++ S.paid.map (due R.parent f))
  cap : (book rs xs).length ≤ 13*s

variable {S : Scaffold V} {R : Rooting V} {a : V → Forest V} {s : ℕ}

theorem opening_perm (S : Scaffold V) : (S.others ++ S.trio).Perm S.opening := by
  classical
  rw [perm_iff_count]
  intro i
  simp only [opening,trio,count_append,count_cons,count_nil]
  omega

theorem Plan.prepare [Fintype V] (b : S.Plan R a s) :
    ∃ rs xs ds, S.Deck R a s rs xs ds := by
  obtain ⟨done,rs,xs,ds,pm,p,cap⟩ := b.start
  have large := b.small
  obtain ⟨ys,len,fr,high⟩ := fresh_singles S.others.length (book rs xs) (s := s) (by omega)
  let us := S.others.zip ys
  have kv : keys us = S.others := zip_keys len
  have vv : values us = ys := zip_values len
  have issued : Issued R.parent a (factor*s) (us ++ rs) xs := by
    refine p.issued.add (by rw [vv]; exact fr) ?_
    rw [vv]
    intro i hi
    obtain ⟨l,u,d⟩ := high i hi
    exact ⟨by omega,by omega,d⟩
  refine ⟨us ++ rs,xs,ds,issued,?_,?_,?_,?_,p.small,?_,?_⟩
  · have eq : (keys rs).Perm (S.trio ++ done.flatMap Block.back) := by
      simpa [marks,keys] using p.vertices
    rw [keys_append,kv,deck]
    apply (eq.append_left S.others).trans
    rw [← append_assoc]
    exact S.opening_perm.append (pm.flatMap_right _)

  · intro w hw
    obtain ⟨i,m,l⟩ := p.completed w (pm.symm.subset hw)
    exact ⟨_,mem_append_right _ m,l⟩
  · obtain ⟨i,m,l⟩ := p.roof
    exact ⟨_,mem_append_right _ m,l⟩
  · simpa [pm.length_eq] using p.count
  · intro f hz fit
    obtain ⟨fu,fr⟩ := fits_append.mp fit
    have pay : values us = S.others.map (due R.parent f) := by
      rw [← fu.read,kv]
      exact map_congr_left (fun x hx => by simp [due,b.valid.at_root x hx,hz,Nat.dist])
    rw [values_append,pay]
    apply ((p.cost _ hz fr).append_left _).trans
    apply (perm_append_comm_assoc ..).trans
    rw [← map_append,← append_assoc]
    exact ((S.opening_perm.append (pm.flatMap_right _)).map _).append_left _
  · rw [book_size,← key_length,kv]
    omega

#print axioms Plan.prepare

end Scaffold
end Cut.Root
