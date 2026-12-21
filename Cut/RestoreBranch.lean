import Cut.RestoreGrow

namespace Cut.Restore.Signed
open Finset

variable {m : Mode} {L : List Edge} {P F : Finset ℤ} {n I : ℕ}

theorem Possible.pair {a b : Forest .fresh} (ha : Possible F n I a) (hb : Possible F n I b)
    (pos : 0 < I) (hf : F.card ≤ I) : Possible F n I (.pair a b) := by
  intro p L P g r room
  rw [Forest.size] at room
  have div := r.fits.2
  obtain ⟨s,hs,h⟩ := g.add_pair (by omega) hf pos r.source r.fits.1 r.bound
  have hx : s ∈ (Signed.pair p s).map Edge.dst := by simp [Signed.pair]
  have hy : p.x - s ∈ (Signed.pair p s).map Edge.dst := by simp [Signed.pair]
  have ne : s ≠ p.x - s := by simpa [Signed.pair] using h.distinct
  have rx := h.ready g hx hs
  have ry := h.ready g hy (by omega)
  obtain ⟨A,X,ra,ga,ka⟩ := ha h.result rx (by simp [Signed.pair]; omega)
  have ry' := ry.after ka (fun _ => h.other hx hy ne)
  obtain ⟨B,Y,rb,gb,kb⟩ := hb ga ry' (by simp [Signed.pair,ra.size]; omega)
  refine ⟨_, Y, .pair ra rb, by rwa [← List.append_assoc, ← List.append_assoc], ?_⟩
  rw [← List.append_assoc, ← List.append_assoc]
  exact fun y t _ => kb y (ka y (h.tickets y t) (h.new_needs hx t)) (h.new_needs hy t)

theorem Possible.path {a b c : Forest .fresh} (ha : Possible F n I a) (hb : Possible F n I b)
    (hc : Possible F n I c) (pos : 0 < I) (hf : F.card ≤ I) : Possible F n I (.path a b c) := by
  intro p L P g r room
  rw [Forest.size] at room
  have div := r.fits.2
  obtain ⟨s,hs,h⟩ := g.add_path (by omega) hf pos r.source r.fits.1 r.bound
  have hx : s ∈ (Signed.path p s).map Edge.dst := by simp [Signed.path]
  have hy : p.x - s ∈ (Signed.path p s).map Edge.dst := by simp [Signed.path]
  have hz : p.x - 2*s ∈ (Signed.path p s).map Edge.dst := by simp [Signed.path]
  have distinct := h.distinct
  simp [Signed.path] at distinct
  have rx := h.ready g hx hs
  have ry := h.ready g hy (by omega)
  have rz := h.ready g hz (by omega)
  obtain ⟨A,X,ra,ga,ka⟩ := ha h.result rx (by simp [Signed.path]; omega)
  have ry' := ry.after ka (fun _ => h.other hx hy (by omega))
  have rz' := rz.after ka (fun _ => h.other hx hz (by omega))
  obtain ⟨B,Y,rb,gb,kb⟩ := hb ga ry' (by simp [Signed.path,ra.size]; omega)
  have rz'' := rz'.after kb (fun _ => h.other hy hz (by omega))
  obtain ⟨C,Z,rc,gc,kc⟩ := hc gb rz'' (by simp [Signed.path,ra.size,rb.size]; omega)
  refine ⟨_, Z, .path ra rb rc, by simpa only [List.append_assoc] using gc, ?_⟩
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  intro y t _
  have tx := ka y (h.tickets y t) (h.new_needs hx t)
  exact kc y (kb y tx (h.new_needs hy t)) (h.new_needs hz t)

/-- Every branch program works after any earlier restoration, including
one containing other branch programs and arbitrary edge insertions. -/
theorem Forest.possible (a : Forest m) (pos : 0 < I) (hf : F.card ≤ I) :
    Possible F n I a := by
  induction a with
  | empty =>
    intro p L P g r room
    exact ⟨_, _, .empty, by simpa using g, by rw [List.append_nil]; exact fun _ t _ => t⟩
  | fork a b ha hb => exact ha.fork hb
  | seed a ha => exact ha.seed pos hf
  | pair a b ha hb => exact ha.pair hb pos hf
  | path a b c ha hb hc => exact ha.path hb hc pos hf
  | twins => exact Possible.twins pos hf
  | half a ha => exact ha.half
  | quarter a ha => exact ha.quarter

theorem Good.branches {p : Anchor} (g : Good L P F n I) (pos : 0 < I) (hf : F.card ≤ I)
    (hp : mag p.x ≤ I) (div : (4 : ℤ) ∣ p.x)
    (a : Forest (if p.x = 0 then .zero else .regular)) (room : L.length + a.size ≤ n) :
    ∃ B R, Realized a p B ∧ Good (L ++ B) R F n I := by
  obtain ⟨B, R, h, out, _⟩ := a.possible pos hf g (Ready.old hp div) room
  exact ⟨B, R, h, out⟩

#print axioms Forest.possible
#print axioms Good.branches

end Cut.Restore.Signed
