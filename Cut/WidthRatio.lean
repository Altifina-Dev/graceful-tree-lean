import Cut.WidthEnds

/-!
Comparison between a cutoff rank and its available width. In the
initial interval of the outer opening we can also use the sharper
bound in terms of B once the rank reaches twice the initial square.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}


include d in
theorem origin_bound : 2*I.origin ≤ 3*(h*h) := by
  have hh := d.parameters.bands.large_height
  unfold Initial.origin
  linarith only [hh,I.translated,Nat.mul_le_mul_right h hh]

include d in
theorem starts_deep (low : Late I s t) : 8*I.k ≤ t := by
  have hh := d.parameters.bands.large_height
  cases s
  · have hb := d.parameters.bands.large_unit
    have := d.parameters.bands.large
    have a := Nat.mul_le_mul_left (B*m) (show 160 ≤ B by omega)
    change h*h+h+2+I.shift+32*(B*B)*m ≤ t at low
    linarith only [low,a,Nat.mul_le_mul_right h hh,I.upper,Nat.zero_le h,Nat.zero_le I.shift,
      Nat.zero_le (B*B*m)]
  · have hl : 16 ≤ I.l := by have := I.inner.low; omega
    change q₀ I.d I.l * I.l ≤ t at low
    linarith only [low,Nat.mul_le_mul_left (q₀ I.d I.l) hl,(inner_near d).1]

include d in
theorem late_span (s : Bool) : I.finalRank s ≤ 131*(h*I.k) := by
  cases s
  · linarith only [outer_span d,Nat.mul_le_mul_left h I.lower,Nat.zero_le (h*I.k)]
  · exact d.parameters.bands.inner_stop I.lower I.upper I.inner.near₁ I.inner.high

variable (c : Conditions J B h W Q n R)
include c

theorem early_ratio (low : h*h ≤ t) (high : t ≤ I.top) :
    let w := ht d false t
    4*w ≤ t ∧ t ≤ 6*h*w := by
  let w := ht d false t
  obtain ⟨_,many,step,top⟩ := early_size d c low high
  have hh := d.parameters.bands.large_height
  have hb : 16 ≤ B := by
    have := d.parameters.bands.large_unit
    have := d.parameters.bands.large
    omega
  have a : t-I.origin ≤ t := Nat.sub_le _ _
  have g : t ≤ I.origin+(t-I.origin) := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
    have h₁ : 16*h ≤ t := (Nat.mul_le_mul_right h (show 16 ≤ h by omega)).trans low
    linarith only [top,Nat.mul_le_mul_left B h₁,Nat.mul_le_mul_right t hb,a]
  · linarith only [step,Nat.mul_le_mul_right w c.height,Nat.mul_le_mul_left h many,origin_bound d,g,
      Nat.zero_le (h*w)]

theorem width_size (s : Bool) (low : (beginAt I s).t ≤ t) (high : t ≤ I.finalRank s) :
    let w := ht d s t
    0 ≤ square d s t ∧ 100000*n*n+2*R ≤ w ∧ 4*w ≤ t ∧ t ≤ 262*h*w := by
  by_cases hl : Late I s t
  · obtain ⟨a,b,c',_⟩ := late_size d c hl high
    refine ⟨a,?_,by have := starts_deep d hl; omega,?_⟩
    · have := c.room
      have := I.lower
      omega
    · linarith only [high,late_span d s,Nat.mul_le_mul_left h b]
  · cases s
    · rw [(outer_first I).1] at low
      have hu : t ≤ I.top := Nat.le_of_not_ge hl
      obtain ⟨pos,many,_⟩ := early_size d c low hu
      obtain ⟨dep,ratio⟩ := early_ratio d c low hu
      exact ⟨pos,by have := c.room; omega,dep,by linarith only [ratio,Nat.zero_le (h*ht d false t)]⟩
    · exact (hl low).elim

theorem high_outer (low : 2*(h*h) ≤ t) (high : t ≤ I.top) :
    t ≤ 16384*B*ht d false t ∧ I.top ≤ 128*B*(h+B*m) := by
  have hh := origin_bound d
  have h₁ := (early_size d c (show h*h ≤ t by omega) high).2.2.1
  constructor
  · have : t ≤ 4*(t-I.origin) := by omega
    linarith only [h₁,this]
  · change I.origin+32*(B*B)*m ≤ _
    change t ≤ I.origin+32*(B*B)*m at high
    linarith only [hh,low,high,Nat.zero_le (B*h)]

#print axioms width_size
#print axioms high_outer

end Cut.Join.Grid.Width
