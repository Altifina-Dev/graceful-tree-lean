import Cut.SlicePlaced

/-!
The earlier neighbor of a new site, when present, is either the
high endpoint or a high position in a narrow window. For both
types of fixed slot, a collision with another small position forces
equal sides, close depths and congruence modulo 24 in half-units.
-/

namespace Cut.Slice
open ScaleHigh Heavy

def slotOrder (p : Slot) := if p.high then -p.depth else p.depth

def Tiny (S : ℤ) (p : Slot) := 0 ≤ p.depth ∧ 1000*p.depth ≤ 310*T S

def Prior (S : ℤ) (p : Slot) := p = zero ∨ p = ⟨false,2⟩ ∨ group S p

def Narrow (S : ℤ) (z : Slot) := Near S z ∧ z.depth%24 = 0

variable {S : ℤ} {p q z y : Slot}

theorem fixed.band_or_slot (a : Large S) (h : fixed S p) :
    SlotOK S p ∨ Band S p.depth := by
  rcases h with i | ⟨j,b,e⟩
  · exact .inl (i.ok a)
  exact .inr (by rw [e]; exact a.donor _ b)

theorem fixed.tiny (a : Large S) (h : fixed S p) : Tiny S p := by
  rcases h.band_or_slot a with i | b
  · exact ⟨by have := i.positive; omega,i.small⟩
  have := a.big
  unfold Band at b
  unfold Tiny T
  omega

theorem fixed.positive (a : Large S) (h : fixed S p) : 0 < p.depth := by
  rcases h.band_or_slot a with i | b
  · have := i.positive
    omega
  have := a.big
  unfold Band at b
  omega

theorem Prior.tiny (a : Large S) (h : Prior S q) : Tiny S q := by
  have := a.big
  rcases h with rfl | rfl | ⟨d,k,i,rfl⟩
  · simp [Tiny,zero,T]
    omega
  · simp [Tiny,T]
    omega
  have := slot_band a k i
  unfold Band at this
  unfold Tiny T
  omega

theorem fixed.no_prior (a : Large S) (h : fixed S p) (b : Prior S q)
    (side : p.high = q.high) (near : 100000 * |p.depth-q.depth| ≤ 2*S)
    (cong : p.depth%24 = q.depth%24) : False := by
  have := a.big
  rcases b with rfl | rfl | ⟨d,k,i,rfl⟩
  · rcases h.band_or_slot a with ok | band
    · have := ok.residue side
      simp only [zero] at cong
      omega
    unfold Band at band
    simp only [zero,abs_eq_max_neg] at near
    omega
  · rcases h.band_or_slot a with ok | band
    · have := ok.residue side
      change p.depth%24 = 2 at cong
      omega
    unfold Band at band
    simp only [abs_eq_max_neg] at near
    omega
  rcases h with o | ⟨j,b,e⟩
  · exact (o.ok a).far (slot_band a k i) |>.not_ge near
  have lo : d ≤ |offset d i| := by
    have := k.lo
    have := offset_size (d := d) (by omega) i
    omega
  have gap := k.far a i.1 b lo
  rw [e,side,slot_high] at near
  rw [abs_sub_comm] at gap
  exact gap.not_ge near

theorem Tiny.collision (a : Large S) (h : Tiny S p) (b : Tiny S q)
    (u : Narrow S z) (v : Narrow S y) (e : cost p z = cost q y) :
    p.high = q.high ∧ 100000 * |p.depth-q.depth| ≤ 2*S ∧ p.depth%24 = q.depth%24 := by
  obtain ⟨⟨k,d⟩,r⟩ := u
  obtain ⟨⟨l,c⟩,s⟩ := v
  have := a.big
  unfold Tiny at h b
  unfold T at h b d c
  simp only [cost,k,l] at e
  cases i : p.high <;> cases j : q.high <;>
    simp [i,j,abs_eq_max_neg] at e ⊢ <;> omega

theorem Tiny.ordered (a : Large S) (h : Tiny S p) (b : Tiny S q)
    (u : Near S z) (v : Near S y) (e : cost p z = cost q y)
    (lt : z.depth < y.depth → slotOrder p ≤ slotOrder q)
    (gt : y.depth < z.depth → slotOrder q ≤ slotOrder p) : p = q := by
  obtain ⟨k,d⟩ := u
  obtain ⟨l,c⟩ := v
  have := a.big
  unfold Tiny at h b
  unfold T at h b d c
  simp only [cost,k,l] at e
  obtain ⟨i,m⟩ := p
  obtain ⟨j,n⟩ := q
  cases i <;> cases j <;> simp [slotOrder,abs_eq_max_neg] at e lt gt h b ⊢ <;> omega

theorem fixed.no_extra (a : Large S) (h : fixed S p) (b : Extra S true q)
    (u : Near S z) (v : Near S y) : cost p z ≠ cost q y := by
  obtain ⟨k,d⟩ := u
  obtain ⟨l,c⟩ := v
  have := a.big
  have g := h.tiny a
  obtain ⟨m,_,n⟩ := b
  simp only [↓reduceIte] at n
  unfold Tiny at g
  unfold T at g d c n
  intro e
  cases i : p.high <;> simp [cost,k,l,m,i,abs_eq_max_neg] at e
  omega

#print axioms fixed.no_prior
#print axioms Tiny.ordered
#print axioms Tiny.collision
#print axioms fixed.no_extra

end Cut.Slice
