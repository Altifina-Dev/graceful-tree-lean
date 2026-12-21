import Cut.MixGroupAllocate

/-!
The uniform threshold for a finite instance now depends on the
upper bound on the number of listed sites and the block width.
In particular it is independent of every smaller site.
-/

namespace Cut.MixSelect
open MixMark MixMenu Pick Finset
open scoped Classical
noncomputable section

universe v g s i a r j

private theorem incidence {G B : Type*} [Fintype G] {d : ℕ} (f : G → B) (i : B)
    {s : Finset G} (h : s.card ≤ d) (sub : ∀ g, f g = i → g ∈ s) :
    (univ.filter (fun g => f g = i)).card ≤ d :=
  (card_le_card fun g m => sub g (mem_filter.mp m).2).trans h

set_option maxHeartbeats 600000 in
theorem on_grid (b d k m D W : ℕ) (C ε : ℝ) (nn : 0 ≤ C) (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ {V : Type v} {G : Type g} {S : Type s} {I : Type i} {A : Type a}
      {R : Type r} {J : Type j} {M : ℕ}
      [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype I] [Inhabited A]
      [Fintype G] [Fintype S]
      (p : Grid V G S M W) (P : Rows (V ⊕ G) R) (u : Menu V I A) (q : Offer S)
      (js : Finset J) (a : J → R → ℝ) (ys : Finset ((I → A) → ℝ)),
    Fintype.card S ≤ D → P.Narrow b → Bounded d u.test → p.Fits P u q →
    P.Clean p.group → (∀ v, P.total (fun e => hit (v ∈ P.covered p.group e)) ≤ u.chance v) →
    P.Light η → (∀ j ∈ js, ∀ e ∈ P.rows, |a j e| ≤ C) → Uniform m ys →
    Fintype.card V + D*M ≤ n → Fintype.card I + 2*(D*M) ≤ n → js.card + ys.card ≤ n^k →
    ∃ x ∈ (menus u.laws).supp, ∃ L : List R,
      (∀ e ∈ L, e ∈ P.rows ∧ ∀ v ∈ P.covered p.group e, u.ready v x) ∧
      L.Pairwise (fun e f => Disjoint (P.covered p.group e) (P.covered p.group f)) ∧
      (∀ j ∈ js, |(L.map (a j)).sum - P.total (a j)| ≤ ε*n) ∧
      Tracks (menus u.laws) ys (ε*n) x := by
  obtain ⟨η,hη,n₀,g⟩ := grouped.{v,g,r,i,a,0,s,j}
    b d k m (2+D) (D*W) C ε nn pos
  refine ⟨η,hη,n₀,?_⟩
  intro n hn V G S I A R J M _ _ _ _ _ _ _ p P u q js a ys few size test fit clean
    charged light costs uni ob nm num
  have groups := p.count.trans (Nat.mul_le_mul_right M few)
  have blocks := p.blocks
  have weight (v : V) :
      P.demand (.inl v) + (∑ g ∈ Rows.containing p.group v, P.demand (.inr g)) ≤
        prob (menus u.laws) (u.ready v) :=
    (P.charge p.group clean v).trans_le (charged v)
  have agree (v : V) : (p.allocate P u q fit).through v = Rows.containing p.group v := by
    ext z
    simp only [Bundle.through,Rows.containing,mem_filter]
    rfl
  obtain ⟨x,hx,L,ready,sep,scores,counts⟩ := g n hn P (p.allocate P u q fit) js a ys size test
    (p.bounded.larger (Nat.add_le_add_left few 2))
    (fun i => incidence p.block i ((p.local_size i).trans (Nat.mul_le_mul_right W few))
      (by intro j e; simpa using e))
    (by intro v; rw [agree]; exact weight v) (fun _ => le_rfl) light costs uni (by omega) (by omega) num
  simp_rw [p.decoded P u q fit] at ready sep
  exact ⟨x,hx,L,ready,sep,scores,counts⟩

#print axioms on_grid

end
end Cut.MixSelect
