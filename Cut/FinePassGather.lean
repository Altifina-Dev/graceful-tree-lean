import Cut.FinePassSign

/-!
Grouping rows into packets. An even row stands alone. An odd row
has a single inner exception. Zero total charge ensures an odd
row of the opposite sign is available to complete its packet.
-/

namespace Cut.Join

open List

def neutral (w : Aux → ℤ) (q : Packet) : Prop :=
  (q.map (fun r => w r.2)).sum = 0

def RowSigns (w : Aux → ℤ) (rows : Packet) : Prop :=
  ∀ r ∈ rows, -1 ≤ w r.2 ∧ w r.2 ≤ 1 ∧ (pairValue r % 2 = 0 ↔ w r.2 = 0)

private theorem sums_nonneg {α : Type} (l : List α) (w : α → ℤ)
    (h : ∀ x ∈ l, 0 ≤ w x) : 0 ≤ (l.map w).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := forall_mem_cons.mp h
    rw [map_cons,sum_cons]
    exact add_nonneg hx (ih hl)

private theorem sums_nonpos {α : Type} (l : List α) (w : α → ℤ)
    (h : ∀ x ∈ l, w x ≤ 0) : (l.map w).sum ≤ 0 := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := forall_mem_cons.mp h
    rw [map_cons,sum_cons]
    exact add_nonpos hx (ih hl)

theorem gather_neutral (w : Aux → ℤ) (rows : Packet) (h : RowSigns w rows)
    (bal : neutral w rows) :
    ∃ qs : List Packet, qs.flatten.Perm rows ∧ ∀ q ∈ qs, proper q ∧ neutral w q := by
  match rows with
  | [] => exact ⟨[],Perm.rfl,by simp⟩
  | r :: rs =>
    obtain ⟨⟨lo,hi,hpar⟩,hr⟩ := forall_mem_cons.mp h
    rw [neutral,map_cons,sum_cons] at bal
    by_cases hz : w r.2 = 0
    · obtain ⟨qs,perm,ok⟩ := gather_neutral w rs hr (by unfold neutral; omega)
      refine ⟨[r] :: qs,perm.cons r,forall_mem_cons.mpr ⟨?_,ok⟩⟩
      simp [neutral,hz,proper,packetValue,hpar.mpr hz]
    · have h' : ∃ u ∈ rs, w r.2 + w u.2 = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hz with neg | pos
        · have := sums_nonpos rs (fun u => w u.2) (fun u hu => by
            have := (hr u hu).2.1
            have : w r.2 + w u.2 ≠ 0 := fun he => hn ⟨u,hu,he⟩
            dsimp only
            omega)
          omega
        · have := sums_nonneg rs (fun u => w u.2) (fun u hu => by
            have := (hr u hu).1
            have : w r.2 + w u.2 ≠ 0 := fun he => hn ⟨u,hu,he⟩
            dsimp only
            omega)
          omega
      obtain ⟨u,hu,opp⟩ := h'
      have hp := perm_cons_erase hu
      have hh := (hp.map (fun z => w z.2)).sum_eq
      rw [map_cons,sum_cons] at hh
      obtain ⟨qs,perm,ok⟩ := gather_neutral w (rs.erase u)
        (fun z hz => hr _ (mem_of_mem_erase hz)) (by unfold neutral; omega)
      refine ⟨[r,u] :: qs,((perm.cons u).trans hp.symm).cons r,forall_mem_cons.mpr ⟨?_,ok⟩⟩
      have := (hr u hu).2.2
      simp only [proper,packetValue,neutral,length_cons,length_nil,map_cons,map_nil,sum_cons,sum_nil]
      omega
termination_by rows.length
decreasing_by
  · simp
  · rw [length_erase_of_mem hu,length_cons]; omega

#print axioms gather_neutral

end Cut.Join
