import Cut.MixOpenCoordinates

/-!
Every paid edge is either internal to the old sites or joins
opposite sides. The latter edges have lengths M+S-h, where h
is the sum of depths.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H : Finset T.V} {p q : T.V → ℤ}
    {X S M : ℕ} {A B : Finset ℕ} {E : Finset (ℕ × ℕ)} {a b : ℕ → T.V}

noncomputable def cross (T : Tree) (a b : ℕ → T.V) (e : ℕ × ℕ) := child T.R (a e.1) (b e.2)

theorem Seating.sub (v : Seating T H p X A B E a b) : H ⊆ A.image a := by
  intro x hx
  obtain ⟨i,m,e,_⟩ := v.sites x hx
  exact mem_image.mpr ⟨i,m,e⟩

theorem Seating.arc (v : Seating T H p X A B E a b) (d : Diagram X S A B E)
    {e : ℕ × ℕ} (h : e ∈ E) :
    cross T a b e ∈ arcs T.R (A.image a ∪ B.image b) := by
  obtain ⟨x,y⟩ := mem_product.mp (d.incidence h)
  have ex : T.R.graph.Adj (a e.1) (b e.2) := by
    rw [T.based.graph]
    exact (v.edges _ x _ y).mpr h
  have l := mem_union_left (B.image b) (mem_image_of_mem a x)
  have r := mem_union_right (A.image a) (mem_image_of_mem b y)
  unfold cross
  rcases child_choice ex with ⟨u,t⟩|⟨u,t⟩
  · rw [u]
    exact mem_arcs.mpr ⟨l,T.R.ne_root ex.ne t,t.symm ▸ r⟩
  rw [u]
  exact mem_arcs.mpr ⟨r,T.R.ne_root ex.ne.symm t,t.symm ▸ l⟩

theorem Seating.cases (v : Seating T H p X A B E a b) {z : T.V}
    (h : z ∈ arcs T.R (A.image a ∪ B.image b)) :
    z ∈ arcs T.R H ∨ ∃ e ∈ E, cross T a b e = z := by
  obtain ⟨hz,nr,hp⟩ := mem_arcs.mp h
  have adj := T.based.adj nr
  rcases mem_union.mp hz with l|l <;> rcases mem_union.mp hp with r|r
  · obtain ⟨m,n⟩ := v.internal _ l _ r adj
    exact .inl (mem_arcs.mpr ⟨m,nr,n⟩)
  · obtain ⟨i,u,rfl⟩ := mem_image.mp l
    obtain ⟨j,w,f⟩ := mem_image.mp r
    refine .inr ⟨(i,j),(v.edges _ u _ w).mp (by rw [f]; exact adj),?_⟩
    exact if_pos f.symm
  · obtain ⟨j,w,rfl⟩ := mem_image.mp l
    obtain ⟨i,u,f⟩ := mem_image.mp r
    refine .inr ⟨(i,j),(v.edges _ u _ w).mp (by rw [f]; exact adj.symm),?_⟩
    have ne : T.R.parent (a i) ≠ b j := by
      intro e
      have t := T.R.fall _ (T.R.ne_root (show a i ≠ b j by rw [f]; exact adj.ne.symm) e)
      rw [e,f] at t
      exact t.not_ge (T.R.fall _ nr).le
    exact if_neg ne
  exact (v.outer _ l _ r adj).elim

theorem Coords.payment (c : Coords T X S M A B a b q)
    (v : Seating T H p X A B E a b) (d : Diagram X S A B E)
    (room : 6*S < M) {e : ℕ × ℕ} (h : e ∈ E) :
    fee T q (cross T a b e) = paidAt S M (e.1+e.2) ∧
      2*(S : ℤ) < fee T q (cross T a b e) := by
  obtain ⟨x,y⟩ := mem_product.mp (d.incidence h)
  have ex : T.R.graph.Adj (a e.1) (b e.2) := by
    rw [T.based.graph]
    exact (v.edges _ x _ y).mpr h
  have cmp := d.separated room x y
  rw [cross,fee_child ex,c.left _ x,c.right _ y,abs_of_neg (by omega)]
  unfold firstAt lastAt paidAt at *
  omega

theorem Coords.short (c : Coords T X S M A B a b q)
    (v : Seating T H p X A B E a b) (d : Diagram X S A B E)
    {z : T.V} (h : z ∈ arcs T.R H) : fee T q z ≤ 2*(S : ℤ) := by
  obtain ⟨u,_,w⟩ := mem_arcs.mp h
  obtain ⟨i,x,e⟩ := mem_image.mp (v.sub u)
  obtain ⟨j,y,f⟩ := mem_image.mp (v.sub w)
  have g : q z = firstAt X i := by rw [← e,c.left _ x]
  have t : q (T.R.parent z) = firstAt X j := by rw [← f,c.left _ y]
  rw [fee,g,t,abs_le,firstAt,firstAt]
  have := d.left _ x
  have := d.left _ y
  omega

theorem Coords.inj (c : Coords T X S M A B a b q)
    (v : Seating T H p X A B E a b) (d : Diagram X S A B E)
    (room : 6*S < M) (old : Set.InjOn (fee T p) (arcs T.R H))
    (eq : Set.EqOn q p H) :
    Set.InjOn (fee T q) (arcs T.R (A.image a ∪ B.image b)) := by
  intro i hi j hj e
  rcases v.cases hi with s|⟨x,hx,rfl⟩ <;> rcases v.cases hj with t|⟨y,hy,rfl⟩
  · rw [old_fee eq s,old_fee eq t] at e
    exact old s t e
  · have := c.short v d s
    have := (c.payment v d room hy).2
    omega
  · have := c.short v d t
    have := (c.payment v d room hx).2
    omega
  rw [(c.payment v d room hx).1,(c.payment v d room hy).1] at e
  exact congrArg (cross T a b) (d.unique hx hy (paid_inj S M e))

#print axioms Coords.inj

end Cut.MixOpen
