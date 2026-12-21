import Cut.SquarePaths
import Cut.LayerRows

/-!
Length control and composition for the path cover in Section 6.
The parameter h is absorbed into B, the threshold for setting a path
aside. Only direct layers increase the bound once it exceeds 2B+10.
-/

namespace Cut.Opening
open List Exchange

private theorem tip_count (ps : List Path) : (ps.flatMap tips).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [flatMap_cons, length_append, ih, length_cons]
    have h : (tips p).length = 2 := rfl
    omega

private theorem edge_count (p : Path) : p.edges.length = 2*p.ys.length := by
  induction p with
  | stop => rfl
  | step _ _ _ ih =>
    rw [Path.edges, Path.ys, length_cons, length_cons, length_cons, ih]
    omega

theorem Covers.count {ps : List Path} {xs ys sums marks : List ℕ}
    (h : Covers ps xs ys sums marks) : marks.length = 2*ps.length :=
  h.marked.length_eq.symm.trans (tip_count _)

private theorem long_count {B : ℕ} (ps : List Path) (long : ∀ p ∈ ps, B < p.edges.length) :
    (B+1)*ps.length ≤ 2*(ps.flatMap Path.ys).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := long p (mem_cons_self ..)
    rw [edge_count] at h
    have := ih (fun q hq => long q (mem_cons_of_mem _ hq))
    rw [length_cons, Nat.mul_succ, flatMap_cons, length_append]
    omega

/-- At the last reservation step b, the held paths use no more Y ranks
than the b ranks of the covered prefix. -/
theorem resting_charge {B : ℕ} {ps rest active : List Path} {xs ys sums marks : List ℕ}
    (h : Covers ps xs ys sums marks) (hp : ps.Perm (rest ++ active))
    (long : ∀ p ∈ rest, B < p.edges.length) :
    (B+1)*(rest.flatMap tips).length ≤ 4*ys.length := by
  have he := ((hp.symm.flatMap_right Path.ys).trans h.y).length_eq
  rw [flatMap_append, length_append] at he
  have := long_count rest long
  rw [tip_count, Nat.mul_left_comm (B+1) 2]
  omega

/-- Number of edges allowed after d direct layers. -/
def budget (B d : ℕ) := 2*B + 10 + 8*d

def Bounded (B d : ℕ) (ps : List Path) :=
  ∀ p ∈ ps, 0 < p.edges.length ∧ p.edges.length ≤ budget B d

theorem bounded_square (d l B : ℕ) (hb : 4*l-2 ≤ B) :
    Bounded B 0 (Initial.family d l) := by
  intro p hp
  have := Initial.family_lengths d l p hp
  unfold budget
  omega

theorem bounded_step {B d : ℕ} {ps rest active : List Path} {ms : List Pairing}
    (starts D : List ℕ) (f g : ℕ → ℕ) (direct : Bool)
    (bound : Bounded B d ps) (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (held : direct = false → ∀ p ∈ active, p.edges.length ≤ B)
    (short : ∀ a ∈ ms, a.1.edges.length ≤ B ∧ a.2.2.edges.length ≤ B) :
    Bounded B (d + direct.toNat) (update rest active ms starts D f g) := by
  intro p h
  rcases mem_append.mp h with hr | hw
  · have := bound p (hp.symm.subset (mem_append_left _ hr))
    unfold budget at *
    omega
  rcases layer_lengths _ _ _ _ _ _ hw with ⟨q,hq,_,h₁,h₂⟩ | ⟨_,_,_,hnew⟩
  · rcases mem_append.mp hq with k | k
    · have hq₀ := bound _ (hp.symm.subset (mem_append_right _ (mem_append_left _ k)))
      unfold budget at *
      cases direct
      · have := held rfl q k
        omega
      · change 0 < _ ∧ p.edges.length ≤ 2*B+10+8*(d+1)
        omega
    · obtain ⟨a,hs,rfl⟩ := mem_map.mp k
      have := short _ hs
      rw [Pairing.splice, merge_length] at h₂
      unfold budget
      omega
  · unfold budget
    omega

/-- One step, including the exact number of paths lost to mergers
and gained from additional first-list marks. -/
theorem advance {N e t w q loss B d : ℕ} (oracle : MatchCentered N e)
    {ps rest active : List Path} {ms : List Pairing}
    {xs ys sums marks starts D finish y lower upper : List ℕ}
    (h : Covers ps xs ys sums marks) (bound : Bounded B d ps)
    (hp : ps.Perm (rest ++ (active ++ ms.flatMap Pairing.pair)))
    (direct : Bool) (held : direct = false → ∀ p ∈ active, p.edges.length ≤ B)
    (short : ∀ a ∈ ms, a.1.edges.length ≤ B ∧ a.2.2.edges.length ≤ B)
    (profile : Profile N t w q loss
      (active.flatMap tips ++ ms.flatMap Pairing.remaining ++ starts ++ D)
      y (D ++ finish) lower upper)
    (target : Moment (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun p => p.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (lower ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)))
    (dense : 2*N+1+D.length ≤ 2*w+q+e)
    (few : 2*e+D.length ≤ N+1) :
    ∃ qs, Covers qs (xs ++ starts ++ (D ++ finish))
      (ys ++ ms.map (fun p => p.2.1) ++ y)
      (sums ++ ms.flatMap Pairing.spent ++ (lower ++ upper))
      (rest.flatMap tips ++ (starts ++ finish)) ∧
      Bounded B (d + direct.toNat) qs ∧ qs.length + ms.length = ps.length + starts.length := by
  obtain ⟨f,g,out⟩ := transition_profile oracle h hp profile target dense few
  exact ⟨_, out, bounded_step starts D f g direct bound hp held short,
    by rw [hp.length_eq]; exact update_count ..⟩

theorem finish_bound {B d : ℕ} {ps rest active : List Path}
    (f g : ℕ → ℕ) (bound : Bounded B d ps) (hp : ps.Perm (rest ++ active)) :
    ∀ p ∈ rest.map (grow [] f g) ++ active,
      0 < p.edges.length ∧ p.edges.length ≤ 2*B+14+8*d := by
  intro p hm
  rcases mem_append.mp hm with hr | ha
  · obtain ⟨q,hq,rfl⟩ := mem_map.mp hr
    have := bound q (hp.symm.subset (mem_append_left _ hq))
    unfold budget at this
    simp only [grow_length, not_mem_nil, if_false]
    omega
  · have := bound p (hp.symm.subset (mem_append_right _ ha))
    unfold budget at this
    omega

#print axioms resting_charge
#print axioms bounded_square
#print axioms advance
#print axioms finish_bound

end Cut.Opening
