import Cut.RootReach

/-!
Three cuts give three new heads. At an internal suffix the loss
from the current head to each new one is at most twelve times
the local scale. Two complete operations end a terminal suffix.
-/

namespace Cut.Root

open G57 List Rows

variable {F G h x y z s g : ℕ} {us : List ℕ}

structure Choice (G x : ℕ) : Prop where
  low : 2*G < x
  high : x < 3*G
  div : modulus ∣ x

theorem Choice.sized (a : Choice G x) (le : G ≤ F) : G < x ∧ Sized F x := by
  have := a.low
  have := a.high
  exact ⟨by omega,by omega,by omega,a.div⟩

theorem Choice.high_self (a : Choice F x) : High F x :=
  ⟨(a.sized le_rfl).1,(a.sized le_rfl).2.2⟩

theorem draw3 (us : List ℕ) (cap : us.length+7 ≤ 100*g) (hh : 12*(factor*g) ≤ h) :
    ∃ x y z, Choice (factor*g) x ∧ Choice (factor*g) y ∧ Choice (factor*g) z ∧
      Fresh us ([x,y,z] ++ [h-x,h-x-y,h-x-y-z,h-2*x,h-x-2*y,h-x-y-2*z]) := by
  obtain ⟨x,hx,xh,xd,fx⟩ := triple_fresh us (h := h)
    (ample_of_count (s := g) (by omega) le_rfl) (by omega)
  obtain ⟨y,hy,yh,yd,fy⟩ := triple_fresh (triple h x ++ us) (h := h-x)
    (ample_of_count (s := g) (by simp [triple]; omega) le_rfl) (by omega)

  obtain ⟨z,hz,zh,zd,fz⟩ := triple_fresh (triple (h-x) y ++ (triple h x ++ us)) (h := h-x-y)
    (ample_of_count (s := g) (by simp [triple]; omega) le_rfl) (by omega)
  refine ⟨x,y,z,⟨hx,xh,xd⟩,⟨hy,yh,yd⟩,⟨hz,zh,zd⟩,(fx.combine (fy.combine fz)).permute ?_⟩
  rw [perm_iff_count]
  intro i
  simp only [triple,count_append,count_cons,count_nil]
  omega

theorem cuts_range (a : Choice G x) (b : Choice G y) (c : Choice G z) (le : G ≤ F)
    (hi : 9950*F ≤ h) (hu : Sized F h) :
    (∀ i ∈ [h-x,h-x-y,h-x-y-z,h-2*x,h-x-2*y,h-x-y-2*z], High F i) ∧
    (∀ i ∈ [h-2*x,h-x-2*y,h-x-y-2*z], h ≤ i+12*G) := by
  have hx := a.high
  have hy := b.high
  have hz := c.high
  have hh := hu.2.1
  have d := hu.2.2
  have da := Nat.dvd_sub d a.div
  have db := Nat.dvd_sub da b.div
  have dc := Nat.dvd_sub db c.div
  have dd := Nat.dvd_sub d (dvd_mul_of_dvd_right a.div 2)
  have de := Nat.dvd_sub da (dvd_mul_of_dvd_right b.div 2)
  have df := Nat.dvd_sub db (dvd_mul_of_dvd_right c.div 2)
  simp [High,da,db,dc,dd,de,df]
  omega

theorem cuts_edges (a : Choice G x) (b : Choice G y) (c : Choice G z) (hi : 12*G ≤ h) :
    lengths h [x,h-x,y,h-x-y,z,h-x-y-z] =
      [h-x,h-2*x,h-x-y,h-x-2*y,h-x-y-z,h-x-y-2*z] := by
  have := a.high
  have := b.high
  have := c.high
  simp [lengths,gap]
  omega

theorem draw2 (us : List ℕ) (cap : us.length+4 ≤ 100*s)
    (hi : 9950*(factor*s) ≤ h) (hu : Sized (factor*s) h) :
    ∃ ys, ys.length = 6 ∧ Fresh us ys ∧ (∀ i ∈ ys, High (factor*s) i) ∧
      (lengths h ys).Perm ys := by
  obtain ⟨x,hx,xh,xd,fx⟩ := triple_fresh us (h := h)
    (ample_of_count (s := s) (by omega) le_rfl) (by omega)
  obtain ⟨y,hy,yh,yd,fy⟩ := triple_fresh (triple h x ++ us) (h := h-2*x)
    (ample_of_count (s := s) (by simp [triple]; omega) le_rfl) (by omega)
  refine ⟨triple h x ++ triple (h-2*x) y,rfl,(fx.combine fy).permute perm_append_comm,?_,?_⟩
  · have hh := hu.2.1
    have d := hu.2.2
    have da := Nat.dvd_sub d xd
    have db := Nat.dvd_sub d (dvd_mul_of_dvd_right xd 2)
    have dc := Nat.dvd_sub db yd
    have dd := Nat.dvd_sub db (dvd_mul_of_dvd_right yd 2)
    simp [High,triple,xd,yd,da,db,dc,dd]
    omega

  · exact (triple_perm (h := h) (x := x) (by omega)).append
      (triple_perm (h := h-2*x) (x := y) (by omega))

#print axioms draw2
#print axioms draw3

end Cut.Root
