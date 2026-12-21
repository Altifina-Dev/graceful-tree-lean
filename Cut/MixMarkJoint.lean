import Cut.MixMarkPool

/-!
Two joint lower bounds for the exact repairs. A compatible set of
at most six designations uses the disjoint witnesses of the dictionary.
Any set of central ports already has disjoint packets.
-/

namespace Cut.MixMark
open MixRepair MixMenu Pick Finset
open scoped Classical
noncomputable section

theorem reindex {I A : Type*} [Fintype I] {p : I → Law A} {f : (I → A) → Prop}
    {d e : DecidableEq I} {x : ℝ} (h : x ≤ prob (@menus I A d p _) f) :
    x ≤ prob (@menus I A e p _) f := by rw [Subsingleton.elim e d]; exact h

theorem relabel {I A : Type*} [Fintype I] {p : I → Law A} {f g : (I → A) → Prop}
    {d e : DecidableEq I} {x : ℝ} (h : x ≤ prob (@menus I A d p _) f)
    (imp : ∀ a, f a → g a) : x ≤ prob (@menus I A e p _) g :=
  (reindex h).trans (prob_mono _ imp)

namespace Pool

variable {A S J : Type*} {path : Bool} {P : Dict.Data A S Resource}
    {D : A → Finset S} {d u : ℕ} [Fintype J]
    (p : Pool path P D J u) (c : Rates (Store.volume (7+u+84)))

abbrev State := p.store.book.State c

def has (a : A) (x : p.State c) :=
  ∃ i : Ticket P D, i.1.val = a ∧ p.store.book.taken c (.inl i) x

def ready (j : J) := p.store.book.taken c (.inr j)

theorem ports {k : ℕ} (t : Finset J) (h : t.card ≤ k) :
    c.θ^k ≤ prob (menus (p.store.book.laws c)) (fun x => ∀ j ∈ t, p.ready c j x) := by
  let f : J → Ticket P D ⊕ J := Sum.inr
  have clear (a) (ha : a ∈ t.image f) (b) (hb : b ∈ t.image f) (ne : a ≠ b) :
      Disjoint (p.store.book.needAll a) (p.store.book.needAll b) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact p.sep i j (fun e => ne (congrArg f e))
  refine relabel (p.store.book.batch c _ (card_image_le.trans h) clear) ?_
  exact fun _ g i hi => g _ (mem_image_of_mem f hi)

theorem designated [DecidableEq A] [DecidableEq S] (h : Dict.Library P 50 7 d D)
    {t : Finset A} (sub : t ⊆ P.tags) (small : t.card ≤ 6) (ok : Dict.Compatible t P.target) :
    c.θ^6 ≤ prob (menus (p.store.book.laws c)) (fun x => ∀ a ∈ t, p.has c a x) := by
  obtain ⟨pick,inD,sep⟩ := h.six sub small ok le_rfl le_rfl
  let ticket (i : ↥t) : Ticket P D := ⟨⟨i.val,sub i.property⟩,⟨pick i,inD i⟩⟩
  let f (i : ↥t) : Ticket P D ⊕ J := .inl (ticket i)
  have link (i : ↥t) : p.store.book.needAll (f i) = P.row i (pick i) := p.single (ticket i)
  have clear (a) (ha : a ∈ t.attach.image f) (b) (hb : b ∈ t.attach.image f) (ne : a ≠ b) :
      Disjoint (p.store.book.needAll a) (p.store.book.needAll b) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [link,link]
    exact sep i j (fun e => ne (congrArg f e))
  have sz : (t.attach.image f).card ≤ 6 := card_image_le.trans (by simpa using small)
  refine relabel (p.store.book.batch c _ sz clear) ?_
  intro x hx a ha
  exact ⟨ticket ⟨a,ha⟩,rfl,hx _ (mem_image_of_mem f (mem_attach _ ⟨a,ha⟩))⟩

#print axioms ports
#print axioms designated

end Pool
end
end Cut.MixMark
