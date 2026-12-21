import Cut.TilesMacro

/-! The three blocks meeting the center provide one packet through
each central value in each column. A zero-sum request uses three
packets. Regroup the six unused entries into two zero-sum rows. -/

namespace Cut.Tiles
open List

def packet (h : ℕ) (c : Fin 3) (t : ℤ) : Row :=
  match c.val with
  | 0 => ⟨t,t+16*h,-2*t-16*h⟩
  | 1 => ⟨-2*t-32*h,t,t+32*h⟩
  | _ => ⟨t-48*h,-2*t+48*h,t⟩

def takeThree (h : ℕ) (a : Row) :=
  [packet h 0 a.x,packet h 1 a.y,packet h 2 a.z]

def leaveTwo (h : ℕ) (a : Row) : List Row :=
  [⟨a.z-48*h,a.x+16*h,a.y+32*h⟩,⟨-2*a.y-32*h,-2*a.z+48*h,-2*a.x-16*h⟩]

variable {h r : ℕ} {a b : Row} {c d : Fin 3} {t u : ℤ}

theorem tile_center (r : ℕ) (ht : -(h : ℤ) ≤ t ∧ t < (h : ℤ)) :
    ∃ k ∈ tiles h r, tileRow h r k = ⟨t,t,-2*t⟩ := by
  by_cases hn : 0 ≤ t
  · refine ⟨(0,t.toNat),mem_tiles.mpr ?_,?_⟩
    · change t.toNat+0 < h ∧ ¬((0 : Fin 16) = 3 ∧ t.toNat = 0)
      omega
    · change Row.mk (0*(h : ℤ)+t.toNat) (0*(h : ℤ)+((t.toNat : ℤ)+0))
        (-(0*(2*(h : ℤ))+(2*(t.toNat : ℤ)+0))) = _
      simp only [Row.mk.injEq]
      omega
  · refine ⟨(1,(t+h).toNat),mem_tiles.mpr ?_,?_⟩
    · change (t+h).toNat+0 < h ∧ ¬((1 : Fin 16) = 3 ∧ (t+h).toNat = 0)
      omega
    · change Row.mk (-1*(h : ℤ)+(t+h).toNat) (-1*(h : ℤ)+(((t+h).toNat : ℤ)+0))
        (-(-1*(2*(h : ℤ))+(2*((t+h).toNat : ℤ)+0))) = _
      simp only [Row.mk.injEq]
      omega

theorem packet_mem (r : ℕ) (c : Fin 3) (ht : |t| < (h : ℤ)) :
    packet h c t ∈ matching h r := by
  rw [abs_lt] at ht
  obtain ⟨k,hk,eq⟩ := tile_center r (And.intro ht.1.le ht.2)
  refine mem_matching.mpr ⟨⟨c.val,by omega⟩,k,hk,?_⟩
  rw [eq]
  rcases col_cases c with rfl | rfl | rfl
  · change Row.mk (0*(16*(h : ℤ))+t) (1*(16*(h : ℤ))+t) (-1*(16*(h : ℤ))+-2*t) =
      Row.mk t (t+16*h) (-2*t-16*h)
    simp only [Row.mk.injEq]
    omega
  · change Row.mk (-2*(16*(h : ℤ))+-2*t) (0*(16*(h : ℤ))+t) (2*(16*(h : ℤ))+t) =
      Row.mk (-2*t-32*h) t (t+32*h)
    simp only [Row.mk.injEq]
    omega
  · change Row.mk (-3*(16*(h : ℤ))+t) (3*(16*(h : ℤ))+-2*t) (0*(16*(h : ℤ))+t) =
      Row.mk (t-48*h) (-2*t+48*h) t
    simp only [Row.mk.injEq]
    omega

theorem packet_col (h : ℕ) (c : Fin 3) (t : ℤ) : col c (packet h c t) = t := by
  rcases col_cases c with rfl | rfl | rfl <;> rfl

theorem packet_unique (ht : |t| < (h : ℤ)) (hu : |u| < (h : ℤ)) :
    packet h c t = packet h d u ↔ c = d ∧ t = u := by
  constructor
  · intro eq
    rw [abs_lt] at ht hu
    have e := congrArg Row.x eq
    rcases col_cases c with rfl | rfl | rfl <;> rcases col_cases d with rfl | rfl | rfl <;>
      simp only [packet] at e <;> omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem takeThree_mem :
    b ∈ takeThree h a ↔ ∃ c : Fin 3, packet h c (col c a) = b := by
  simp only [takeThree,mem_cons,not_mem_nil,or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨c,rfl⟩
    rcases col_cases c with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem leaveTwo_total (h : ℕ) (ha : a.Balanced) (hb : b ∈ leaveTwo h a) : b.Balanced := by
  simp only [leaveTwo,mem_cons,not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl <;> unfold Row.Balanced at ha ⊢ <;> dsimp <;> omega

theorem packet_release (h : ℕ) (a : Row) (c : Fin 3) :
    ((takeThree h a).map (col c)).Perm (col c a :: (leaveTwo h a).map (col c)) := by
  rcases col_cases c with rfl | rfl | rfl
  · exact Perm.cons _ (Perm.swap _ _ [])
  · exact Perm.swap _ _ [_]
  · exact (reverse_perm [-2*a.x-16*h,a.y+32*h,a.z]).symm

#print axioms packet_mem
#print axioms packet_unique
#print axioms leaveTwo_total
#print axioms packet_release

end Cut.Tiles
