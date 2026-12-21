import Cut.ManyTrim
import Cut.BurnStep

/-! The fractional matching on a centered interval. Twice the maximum
absolute coordinate of a balanced row is the sum of its absolute
coordinates. The latter formula separates the three column sums. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

def band (r : ℕ) := Icc (-(r:ℤ)) (r:ℤ)

theorem mem_band {r : ℕ} {x : ℤ} : x ∈ band r ↔ |x| ≤ (r:ℤ) := by
  rw [band,mem_Icc,abs_le]

@[simp] theorem band_card (r : ℕ) : (band r).card = 2*r+1 := by
  rw [band,Int.card_Icc]
  omega

abbrev Cell (r : ℕ) := ↥(band r)
abbrev Vertex (r : ℕ) := Fin 3 × Cell r
abbrev Legal (r : ℕ) := {e : Row // e.Balanced ∧ ∀ i, col i e ∈ band r}

variable {r : ℕ}

def entry (e : Legal r) (i : Fin 3) : Cell r := ⟨col i e.val,e.property.2 i⟩

private theorem agree {a b : Row} (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) :
    a = b := by cases a; cases b; exact (Row.mk.injEq ..).mpr ⟨x,y,z⟩

theorem entry_inj : Function.Injective (entry (r := r)) := by
  intro e f h
  have eq (i : Fin 3) : col i e.val = col i f.val := congrArg Subtype.val (congrFun h i)
  apply Subtype.ext
  exact agree (eq 0) (eq 1) (eq 2)

noncomputable instance legalFintype (r : ℕ) : Fintype (Legal r) :=
  Fintype.ofInjective entry entry_inj

def edge (e : Legal r) : Finset (Vertex r) := univ.image (fun i => (i,entry e i))

theorem mem_edge {e : Legal r} {i : Fin 3} {x : Cell r} :
    (i,x) ∈ edge e ↔ col i e.val = x.val := by
  simp [edge,entry,Subtype.ext_iff]

theorem edge_card (e : Legal r) : (edge e).card = 3 := by
  rw [edge,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]
  rfl

theorem determine {e f : Legal r} {i j : Fin 3} (ne : i ≠ j)
    (hi : col i e.val = col i f.val) (hj : col j e.val = col j f.val) : e = f := by
  have b := e.property.1
  have c := f.property.1
  unfold Row.Balanced at b c
  apply Subtype.ext
  refine agree ?_ ?_ ?_ <;>
    rcases col_cases i with rfl | rfl | rfl <;>
    rcases col_cases j with rfl | rfl | rfl <;>
    first | contradiction | simp only [col] at hi hj; omega

theorem linear (r : ℕ) : LinearRows (edge (r := r)) := by
  refine ⟨fun e => ⟨card_pos.mp (by rw [edge_card]; decide),(edge_card e).le⟩,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ne e f ex ey fx fy
  simp only [mem_edge] at ex ey fx fy
  refine determine (i:=i) (j:=j) ?_ (ex.trans fx.symm) (ey.trans fy.symm)
  rintro rfl
  exact ne (Prod.ext rfl (Subtype.ext (ey.symm.trans ex)))

def partners (r : ℕ) (x : ℤ) := Icc (max (-(r:ℤ)) (-x-r)) (min (r:ℤ) (-x+r))

theorem mem_partners {x y : ℤ} :
    y ∈ partners r x ↔ y ∈ band r ∧ -x-y ∈ band r := by
  simp only [partners,band,mem_Icc,max_le_iff,le_min_iff]
  omega

theorem project {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : Cell r) (g : ℤ → ℤ) :
    ∑ e ∈ star edge (i,x), g (col j e.val) = ∑ y ∈ partners r x.val, g y := by
  have value (e : Legal r) (he : e ∈ star edge (i,x)) : col i e.val = x.val :=
    mem_edge.mp (mem_filter.mp he).2
  refine sum_bij (fun e _ => col j e.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    have eq := (Burn.permuted_sum ij ik jk e.val).symm.trans e.property.1
    rw [value e he] at eq
    exact mem_partners.mpr ⟨e.property.2 j,by
      rw [show -x.val - col j e.val = col k e.val by omega]
      exact e.property.2 _⟩
  · intro e he f hf h
    exact determine ij ((value e he).trans (value f hf).symm) h
  · intro y hy
    obtain ⟨hy,hz⟩ := mem_partners.mp hy
    let a := Burn.rowOf (fun c => if c = i then x.val else if c = j then y else -x.val-y)
    have read (c) : col c a = if c = i then x.val else if c = j then y else -x.val-y :=
      Burn.read_row _ _
    have legal : a.Balanced ∧ ∀ c, col c a ∈ band r := by
      constructor
      · rw [Row.Balanced,Burn.permuted_sum ij ik jk]
        simp only [read,if_true,Ne.symm ij,Ne.symm ik,Ne.symm jk,if_false]
        omega
      intro c
      rw [read]
      split
      · exact x.property
      split
      · exact hy
      exact hz
    refine ⟨⟨a,legal⟩,mem_filter.mpr ⟨mem_univ _,mem_edge.mpr ?_⟩,?_⟩
    · exact (read _).trans (if_pos rfl)
    exact (read _).trans ((if_neg (Ne.symm ij)).trans (if_pos rfl))

#print axioms project
end
end Cut.Many
