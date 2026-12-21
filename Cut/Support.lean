import Cut.Separate

/-! A finite index set for each perturbation and each requested or
auxiliary entry. -/
namespace Cut.Rotation.Fresh

open Point List

def vars (s : ℕ) : Finset Var :=
  Finset.range s ×ˢ ({p,q,r,t} : Finset Point)

def grid (s : ℕ) (es : List Edge) : Finset Tag :=
  es.toFinset ×ˢ ((es.map some ++ [none]).toFinset ×ˢ Finset.range s)

variable {s : ℕ} {es : List Edge}

theorem mem_vars {v : Var} : v ∈ vars s ↔ Valid s v := by
  rcases v with ⟨i,a⟩
  cases a <;> simp [vars,Valid]

theorem mem_grid {g : Tag} : g ∈ grid s es ↔ Live s es g := by
  rcases g with ⟨d,_ | e,i⟩ <;> simp [grid,Live]

theorem grid_size (hc : es.length ≤ 6) (s : ℕ) : (grid s es).card ≤ 42*s := by
  have ha := es.toFinset_card_le.trans hc
  have hb : (es.map some ++ [none]).toFinset.card ≤ 7 := by
    refine le_trans (List.toFinset_card_le _) ?_
    simp; omega
  rw [grid,Finset.card_product,Finset.card_product,Finset.card_range,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)

theorem cells_nodup (nd : es.Nodup) (s : ℕ) (d : Edge) : (cells s es d).Nodup := by
  induction es with
  | nil =>
    simp only [cells,map_nil,nil_append,flatMap_cons,flatMap_nil,append_nil]
    exact nodup_range.map (by intro i j h; simp at h; exact h)
  | cons e es ih =>
    have h : cells s (e::es) d =
        ((range s).map fun i => (d,some e,i)) ++ cells s es d := by simp [cells]
    obtain ⟨hn,hd⟩ := nodup_cons.mp nd
    rw [h,nodup_append]
    refine ⟨nodup_range.map (by intro i j h; simp at h; exact h),ih hd,?_⟩
    rintro g hg _ h' rfl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hg
    rw [mem_cells] at h'
    exact hn (h'.2.1 e rfl)

theorem unit_coeff {g : Tag} (hs : 3 ≤ s) (hg : Live s es g) (a : Var)
    (ht : coeff s g a ≠ 0) : coeff s g a = 1 ∨ coeff s g a = -1 := by
  rw [code] at ht ⊢
  let u := shape g.1 g.2.1
  have hb : Within 1 u.1 ∧ Within 1 u.2 := by
    unfold u
    cases g.2.1 with
    | none => simp [Within,shape]
    | some e =>
      simp only [shape,weights]
      generalize role e g.1.1 = b,role e g.1.2 = c
      cases b <;> cases c <;> simp [Within,rwgt,twgt]
  have hi := hg.2.2
  have hn : g.2.2 ≠ next s g.2.2 := by unfold next; split <;> omega
  have hu : Within 1 (wave s g.2.2 u a.1) := by
    unfold Within at *
    unfold wave
    split_ifs <;> omega
  have hv : Within 1 (pole (source g) a.2) := by unfold Within pole; split_ifs <;> omega
  change wave s g.2.2 u a.1 * pole (source g) a.2 ≠ 0 at ht
  change wave s g.2.2 u a.1 * pole (source g) a.2 = 1 ∨
    wave s g.2.2 u a.1 * pole (source g) a.2 = -1
  generalize wave s g.2.2 u a.1 = x,pole (source g) a.2 = y at *
  unfold Within at hu hv
  have hx : x = 1 ∨ x = -1 ∨ x = 0 := by omega
  rcases hx with rfl | rfl | rfl <;> simp at ht ⊢ <;> omega

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.unit_coeff
