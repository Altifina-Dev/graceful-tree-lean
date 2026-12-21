import Cut.DoubleBridge

/-!
Separate the two labels of the contracted edge, restoring P and P+t.
When w is present, its edges supply P-t and the old length t.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

variable {A : Rooting V} {r : V → V} {g : V → ℕ}

namespace Bridge

variable (b : Bridge A a u₀ v e z w)
include b

theorem open_up (one : Root.Principle.{u}) (size : Root.Λ*Fintype.card V ≤ D)
    (large : 4*D < P) (graph : A.graph = R.graph) : Restored R a u₀ v D P := by
  classical
  obtain ⟨r,f,sm,fu,fv,_,pair,pos,apart,keep⟩ := b.contract one size
  let t := f e
  have ht : 0 < t := pos
  have he : t ≤ D := sm.limit e
  let g (x : V) := if x = v then P else if x = e then P+t else if x = w then P-t else f x
  have gv : g v = P := by simp [g]
  have ge : g e = P+t := by simp [g,b.ev]
  have gw (h : w ≠ v) : g w = P-t := by simp [g,h,b.ew.symm]
  have ordinary (x : V) (xv : x ≠ v) (xe : x ≠ e) (xw : x ≠ w) : g x = f x :=
    by simp [g,xv,xe,xw]
  have gu : g u₀ = 0 := (ordinary _ b.uv b.ue.ne b.uw).trans fu
  have gz : g z = t := (ordinary _ b.zv b.ez.ne.symm b.zw).trans pair.symm
  have kind (x : V) :
      (x = v ∧ g x = P) ∨ (x = e ∧ g x = P+t) ∨
      (x = w ∧ w ≠ v ∧ g x = P-t) ∨
      (x ≠ v ∧ x ≠ e ∧ x ≠ w ∧ g x = f x ∧ g x ≤ D) := by
    by_cases xv : x = v
    · exact .inl ⟨xv,xv ▸ gv⟩
    by_cases xe : x = e
    · exact .inr (.inl ⟨xe,xe ▸ ge⟩)
    by_cases xw : x = w
    · subst x
      exact .inr (.inr (.inl ⟨rfl,xv,gw xv⟩))
    exact .inr (.inr (.inr ⟨xv,xe,xw,ordinary _ xv xe xw,
      (ordinary _ xv xe xw).trans_le (sm.limit x)⟩))
  have inj : Function.Injective g := by
    intro x y eq
    rcases kind x with ⟨hx,h⟩|⟨hx,h⟩|⟨hx,_,h⟩|⟨xv,xe,xw,h,h'⟩ <;>
      rcases kind y with ⟨hy,j⟩|⟨hy,j⟩|⟨hy,_,j⟩|⟨yv,ye,yw,j,j'⟩
    all_goals first | omega | exact hx.trans hy.symm |
      exact apart x y xv xe xw yv ye yw (h.symm.trans (eq.trans j))
  have raised (x : V) (hx : x ≠ w ∨ w = v) : g x = f x ∨ g x = P+f x := by
    rcases kind x with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h,_⟩|⟨_,_,_,h,_⟩
    · right; rw [h,fv,add_zero]
    · exact .inr h
    · exact (h (hx.resolve_left (not_not.mpr rfl))).elim
    · exact .inl h
  have extra (mid : w ≠ v) : Paid A g D P t ∧ Paid A g D P (P-t) := by
    obtain ⟨up,wp,_⟩ := b.between mid
    have hu := A.adj_parent (x := u₀) (fun h => b.uv (h.trans b.root))
    have hw := A.adj_parent (x := w) (fun h => mid (h.trans b.root))
    rw [up] at hu
    rw [wp] at hw
    exact ⟨Paid.edge hw (by rw [gw mid,gv]; unfold Nat.dist; omega),
      Paid.edge hu (by rw [gu,gw mid]; unfold Nat.dist; omega)⟩
  have bands : Bands A g D P t := by
    intro x
    rcases kind x with ⟨_,h⟩|⟨_,h⟩|⟨_,mid,h⟩|⟨_,_,_,_,h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h,(extra mid).1⟩))
    · exact .inl h
  have recovered (x) : Paid A g D P (f x) := by
    refine sm.recover large bands ?_ x
    intro y fixed ne
    obtain ⟨yu,yw⟩ := keep _ fixed ne
    refine ⟨raised _ (.inl yw),raised _ (or_iff_not_imp_right.mpr (b.no_parent _ yu)),?_,?_⟩
    · intro hi lo
      by_cases mid : w = v
      · have ey := inj (hi.trans ge.symm)
        have py := inj (lo.trans gu.symm)
        rw [ey] at py
        exact (back (b.direct mid) b.ue.ne py).elim
      exact (extra mid).1
    · intro _ lo
      exact (yu (inj (lo.trans gu.symm))).elim
  refine restore size gu gv inj ?_ ?_ ?_
  · intro x hx
    rcases kind x with ⟨_,h⟩|⟨_,h⟩|⟨rfl,mid,_⟩|⟨_,_,_,_,h⟩
    · omega
    · omega
    · exact ((b.between mid).2.2.2 hx).elim
    · omega
  · intro x
    rcases bands x with h|h|h|⟨h,_⟩ <;> omega
  · intro x
    apply Paid.change graph
    rcases kind x with ⟨_,h⟩|⟨_,h⟩|⟨_,mid,h⟩|⟨_,_,_,h,_⟩
    · exact Paid.edge b.ez (by rw [ge,gz,h]; unfold Nat.dist; omega)
    · exact Paid.edge b.ue (by rw [gu,ge,h]; unfold Nat.dist; omega)
    · rw [h]; exact (extra mid).2
    · rw [h]; exact recovered x

#print axioms open_up

end Bridge
end Cut.Double
