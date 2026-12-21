import Cut.RestoreForest

namespace Cut.Restore.Signed
open Finset

variable {m : Mode} {L B : List Edge} {P F R : Finset ℤ} {n I : ℕ}

def Possible (F : Finset ℤ) (n I : ℕ) {m : Mode} (a : Forest m) :=
  ∀ {p L P}, Good L P F n I → Ready m p L P n I → L.length + a.size ≤ n →
    ∃ B R, Realized a p B ∧ Good (L ++ B) R F n I ∧ Keeps m p L P (L ++ B) R

private theorem forced_keep {x y : ℤ} {p : Anchor} (t : ticket L P x)
    (ne : mag y ≠ mag x) : ticket (L ++ singletonEdge p y) P x := by
  refine ⟨t.1, ?_⟩
  have := t.2
  simp only [unused, List.map_append, List.mem_append, singletonEdge, List.map_cons,
    List.map_nil, List.mem_singleton, Edge.depth] at this ⊢
  exact fun h => h.elim this ne.symm

private theorem commit {p : Anchor} {y : ℤ} (g : Good L P F n I) (canonical : p = placed p.x)
    (t : ticket L P y) (e : 2*y = p.x) : Good (L ++ singletonEdge p y) P F n I := by
  have h := g.half t e
  rwa [← canonical] at h

theorem Possible.half {a : Forest .short} (h : Possible F n I a) :
    Possible F n I (.half a) := by
  intro p L P g r room
  have nz := r.fits.1
  have div := r.fits.2.1
  let y := p.x / 2
  have e : 2*y = p.x := by unfold y; omega
  have t := r.tickets y (Or.inl e)
  have g' := commit g r.fits.2.2 t e
  have r' : Ready .short (placed y) (L ++ singletonEdge p y) P n I := by
    refine ⟨Or.inr rfl, (g.clean.depth t.1).2.1, ?_, ?_⟩
    · change y ≠ 0 ∧ (2 : ℤ) ∣ y ∧ _
      exact ⟨by omega, by omega, rfl⟩
    · intro z hz
      change 2*z = y at hz
      exact forced_keep (r.tickets z (Or.inr (by omega))) (by unfold mag; omega)
  rw [Forest.size] at room
  obtain ⟨A,R,real,gA,k⟩ := h g' r' (by simp [singletonEdge]; omega)
  refine ⟨_, R, .half e real, by rwa [← List.append_assoc], ?_⟩
  rw [← List.append_assoc]
  intro z hz ind
  apply k z (forced_keep hz (fun bad => ind _ bad (Or.inl e)))
  intro w eq hw
  change 2*w = y at hw
  exact ind w eq (Or.inr (by omega))

theorem Possible.quarter {a : Forest .last} (h : Possible F n I a) :
    Possible F n I (.quarter a) := by
  intro p L P g r room
  have nz := r.fits.1
  have div := r.fits.2.1
  let y := p.x / 2
  have e : 2*y = p.x := by unfold y; omega
  have t := r.tickets y e
  have g' := commit g r.fits.2.2 t e
  have r' : Ready .last (placed y) (L ++ singletonEdge p y) P n I :=
    ⟨Or.inr rfl, (g.clean.depth t.1).2.1, by change y ≠ 0; omega, by simp [Mode.needs]⟩
  rw [Forest.size] at room
  obtain ⟨A,R,real,gA,k⟩ := h g' r' (by simp [singletonEdge]; omega)
  refine ⟨_, R, .quarter e real, by rwa [← List.append_assoc], ?_⟩
  rw [← List.append_assoc]
  intro z hz ind
  exact k z (forced_keep hz (fun bad => ind _ bad e)) (by simp [independent, Mode.needs])

theorem Possible.fork {a : Forest m.closed} {b : Forest m} (ha : Possible F n I a)
    (hb : Possible F n I b) : Possible F n I (.fork a b) := by
  intro p L P g r room
  rw [Forest.size] at room
  obtain ⟨A, X, ra, ga, ka⟩ := ha g r.closed (by omega)
  have r' : Ready m p (L ++ A) X n I :=
    ⟨r.source, r.bound, r.fits, fun y hy => ka.closed y (r.tickets y hy)⟩
  obtain ⟨B, Y, rb, gb, kb⟩ := hb ga r' (by rw [List.length_append,ra.size]; omega)
  refine ⟨_, Y, .fork ra rb, by rwa [← List.append_assoc], ?_⟩
  rw [← List.append_assoc]
  exact fun y t => kb y (ka.closed y t)

theorem Possible.seed {a : Forest .fresh} (ha : Possible F n I a) (pos : 0 < I)
    (hf : F.card ≤ I) : Possible F n I (.seed a) := by
  intro p L P g r room
  rw [Forest.size] at room
  obtain ⟨s,hs,h⟩ := g.zero (by omega) hf pos (p := p) r.fits
  have hx : s ∈ (singletonEdge p s).map Edge.dst := by simp [singletonEdge]
  obtain ⟨A,X,ra,ga,ka⟩ := ha h.result (h.ready g hx hs) (by simp [singletonEdge]; omega)
  refine ⟨_, X, .seed ra, by rwa [← List.append_assoc], ?_⟩
  rw [← List.append_assoc]
  exact fun y t _ => ka y (h.tickets y t) (h.new_needs hx t)

theorem Possible.twins (pos : 0 < I) (hf : F.card ≤ I) : Possible F n I .twins := by
  intro p L P g r room
  obtain ⟨s, hs, h⟩ := g.add_pair (by omega) hf pos r.source r.fits r.bound
  exact ⟨_, _, .twins, h.result, fun y t _ => h.tickets y t⟩

theorem Extension.distinct (h : Extension L B P F n I) : (B.map Edge.dst).Nodup := by
  have distinct := h.result.unique
  rw [List.map_append, List.nodup_append] at distinct
  apply List.Nodup.of_map mag
  rw [List.map_map]
  exact distinct.2.1

theorem Ready.after {x z : ℤ} {A : List Edge} {X : Finset ℤ}
    (r : Ready .fresh (placed z) A X n I) (k : Keeps .fresh (placed x) A X L P)
    (h : ∀ y, Mode.fresh.needs (placed z) y → independent .fresh (placed x) y) :
    Ready .fresh (placed z) L P n I :=
  ⟨r.source, r.bound, r.fits, fun y hy => k y (r.tickets y hy) (h y hy)⟩

#print axioms Possible.half
#print axioms Possible.quarter

end Cut.Restore.Signed
