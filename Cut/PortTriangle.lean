import Cut.FiberOrbit
import Cut.Distinct
import Cut.PortSpace
import Cut.TilesBatch

/-!
Triangle requests. Read the three oriented differences of each potential
around a cycle. The column sums supply a potential for the whole request
even when the individual requested rows have not been matched.
-/

namespace Cut.Fibers
open List Rotation Rotation.Point
open Tiles (Row Distinct)

private def side (c : Fin 3) : Edge :=
  match c.val with
  | 0 => (q,p)
  | 1 => (r,q)
  | _ => (p,r)

private def index (e : Edge) : Fin 3 :=
  if e = (q,p) then 0 else if e = (r,q) then 1 else 2

private theorem index_side (c : Fin 3) : index (side c) = c := by
  rcases Tiles.col_cases c with rfl | rfl | rfl <;> decide

private theorem side_mem (c : Fin 3) : side c ∈ three := by
  rcases Tiles.col_cases c with rfl | rfl | rfl <;> decide

private theorem oriented : Oriented three := by
  intro i j
  cases i <;> cases j <;> decide

private def triangleRow (f : Pot) : Row := ⟨read (q,p) f, read (r,q) f, read (p,r) f⟩

private theorem triangle_balanced (A : List Pot) :
    ∀ a ∈ A.map triangleRow, a.Balanced := by
  intro a ha
  obtain ⟨f,_,rfl⟩ := mem_map.mp ha
  change f q - f p + (f r - f q) + (f p - f r) = 0
  omega

private theorem triangle_col (c : Fin 3) (A : List Pot) :
    (A.map triangleRow).map (Tiles.col c) = A.map (read (side c)) := by
  rw [map_map]
  rcases Tiles.col_cases c with rfl | rfl | rfl <;> rfl

private def potential (req : Fin 3 → List ℤ) : Pot
  | p => 0
  | q => (req 0).sum
  | r => -(req 2).sum
  | t => 0

private theorem compatible {req : Fin 3 → List ℤ}
    (total : (req 0).sum + (req 1).sum + (req 2).sum = 0)
    (e : Edge) (he : e ∈ three) : (req (index e)).sum = read e (potential req) := by
  simp only [three,mem_cons,not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · change (req 0).sum = (req 0).sum - 0
    omega
  · change (req 1).sum = -(req 2).sum - (req 0).sum
    omega
  · change (req 2).sum = 0 - -(req 2).sum
    omega

variable {s : ℕ} {K : ℤ} {req : Fin 3 → List ℤ} {damaged : Fin 3 → Finset ℤ}

/-- The released columns contain exactly the requests and the return rows.
All entries in both lists are distinct within their own column. -/
theorem triangle (hs : 3 ≤ s) (hk : 10^10 ≤ K) (small : 100000*(s : ℤ) ≤ K)
    (hd : ∀ c, ((damaged c).card : ℤ) ≤ K/10000)
    (len : ∀ c, (req c).length = s) (nd : ∀ c, (req c).Nodup)
    (total : (req 0).sum + (req 1).sum + (req 2).sum = 0)
    (avail : ∀ c, ∀ x ∈ req c, |x| ≤ K ∧ Clear x ∧ x ∉ damaged c) :
    ∃ A B : List Row, Distinct A ∧ Distinct B ∧
      (∀ a ∈ A, a.Balanced) ∧ (∀ b ∈ B, b.Balanced) ∧
      (∀ c, (A.map (Tiles.col c)).Perm (req c ++ B.map (Tiles.col c))) ∧
      ∀ a ∈ A, ∀ c, |Tiles.col c a| ≤ 6*K ∧ Clear (Tiles.col c a) ∧
        Tiles.col c a ∉ damaged c := by
  have rich := port_space (orbit P) (orbit Q) (fun e => damaged (index e))
    (orbit_card _) (orbit_card _) (fun e => hd _) hk small three
  have bounded (c) (x) (hx : x ∈ req c) : Within K x := by
    have := (avail c x hx).1
    rw [abs_eq_max_neg] at this
    unfold Within
    omega
  obtain ⟨A,B,h⟩ := distinct_rotation (S := potential req) (req := fun e => req (index e))
    hs (by omega) oriented (by decide) (by decide) Fresh.degree_three
    (fun e he => ⟨len _,compatible total e he,bounded _⟩) (fun _ _ => nd _)
    (fun e _ x hx => by
      have h := avail (index e) x hx
      exact ⟨by have := bounded _ _ hx; unfold Within at *; omega, h.2.1.1,h.2.1.2,h.2.2⟩) rich
  have out (c : Fin 3) := h (side c) (side_mem c)
  have perm (c : Fin 3) :
      ((A.map triangleRow).map (Tiles.col c)).Perm
        (req c ++ (B.map triangleRow).map (Tiles.col c)) := by
    rw [triangle_col,triangle_col]
    simpa only [index_side] using (out c).1
  have distinct : Distinct (A.map triangleRow) := fun c =>
    (triangle_col c A).symm ▸ (out c).2.1
  refine ⟨_,_,distinct,?_,triangle_balanced A,triangle_balanced B,perm,?_⟩
  · exact fun c => (nodup_append.mp ((perm c).nodup (distinct c))).2.1
  · intro a ha c
    have mem : Tiles.col c a ∈ A.map (read (side c)) :=
      (triangle_col c A) ▸ mem_map.mpr ⟨a,ha,rfl⟩
    obtain ⟨⟨_,hp,hq,hn⟩,hw⟩ := (out c).2.2 _ mem
    rw [index_side] at hn
    exact ⟨by rw [abs_eq_max_neg]; unfold Within at hw; omega, ⟨hp,hq⟩,hn⟩

#print axioms triangle

end Cut.Fibers
