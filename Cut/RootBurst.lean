import Cut.RootCuts

/-!
Account for the new labels, outstanding debts and actual duties
when a single suffix issues the next three heads.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*} {p : V → V} {a : V → Forest V} {rs xs : Rows V}
    {s g h : ℕ} {w : Block V}

structure Burst (p : V → V) (w u v t : Block V) (h g s : ℕ)
    (ps : Queue V) (us : Rows V) (ds : List ℕ) : Prop where
  order : ps.map Prod.fst = [u,v,t]
  heads : marks ps ⊆ us
  levels : ∀ z ∈ ps, h ≤ z.2 + 12*(factor*g)
  count : ds.length = 3
  small : ∀ d ∈ ds, d < 3*(factor*s)
  vertices : (keys us).Perm (w.tail ++ keys (marks ps))
  cost : ∀ f, fits us f → f w.a = h →
    (values us).Perm (ds ++ w.tail.map (due p f))

theorem burst (u v t : Block V) (arc : Follows p w.a w.tail)
    (ok : ∀ x ∈ w.lows, (a x).under p x ∧ (a x).shallow 41)
    (issued : Issued p a (factor*s) rs xs)
    (cap : (book rs xs).length + 9 + weight a w.lows + 1 ≤ 100*g)
    (le : g ≤ s) (hi : 9950*(factor*s) ≤ h) (hu : Sized (factor*s) h) :
    ∃ ps us ds ys, Burst p w u v t h g s ps us ds ∧ Issued p a (factor*s) (us ++ rs) ys ∧
      (book (us ++ rs) ys).length = (book rs xs).length + 9 + weight a w.lows := by

  have gl := Nat.mul_le_mul_left factor le
  have hh : 12*(factor*g) ≤ h := by omega
  obtain ⟨x,y,z,ax,ay,az,fr⟩ := draw3 _ (g := g) (show (book rs xs).length+7 ≤ 100*g by omega) hh
  obtain ⟨high,levels⟩ := cuts_range ax ay az gl hi hu
  let ps : Queue V := [(u,h-2*x),(v,h-x-2*y),(t,h-x-y-2*z)]
  let lo : Rows V := [(w.b,x),(w.d,y),(w.f,z)]
  let up : Rows V := [(w.c,h-x),(w.e,h-x-y),(w.g,h-x-y-z)] ++ marks ps
  have low : ∀ i ∈ values lo, factor*g < i ∧ Sized (factor*s) i := by
    simp [values,lo,ax.sized gl,ay.sized gl,az.sized gl]
  obtain ⟨ys,e,b⟩ := issued.mix (us := lo) (vs := up) fr ok low high cap
  refine ⟨ps,lo ++ up,[x,y,z],ys,⟨rfl,?_,?_,rfl,?_,?_,?_⟩,e,b⟩
  · intro j hj
    exact mem_append_right _ (mem_append_right _ hj)
  · simpa [ps] using levels
  · have := ax.high
    have := ay.high
    have := az.high
    simp
    omega
  · classical
    rw [perm_iff_count]
    intro i
    simp only [keys,Block.tail,lo,up,marks,ps,map_cons,map_nil,cons_append,nil_append,count_cons]
    omega
  · intro f hf head
    have read : w.tail.map f = [x,h-x,y,h-x-y,z,h-x-y-z] := by
      simp only [fits,lo,up,cons_append,nil_append,forall_mem_cons] at hf
      obtain ⟨hb,hd,hf,hc,he,hg,_⟩ := hf
      simp only [Block.tail,map_cons,map_nil,hb,hc,hd,he,hf,hg]
    rw [arc.pay,head,read,cuts_edges ax ay az hh,perm_iff_count]
    intro i
    simp only [values,lo,up,marks,ps,map_cons,map_nil,cons_append,nil_append,count_cons]
    omega

#print axioms burst

end Cut.Root
