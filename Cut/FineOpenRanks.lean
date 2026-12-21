import Cut.JoinStemTracks
import Cut.JoinStemSelection

/-!
Project the exceptional endpoints to their inner ranks. Distinctness
of the planted ranks implies distinctness of the labeled endpoints,
and the inner payment rule gives the exact list of lengths.
-/

namespace Cut.Join.Grid

open List G57

variable {N k n₁ n₂ A : ℕ} (u : Layout (2*k-1) N n₁ n₂ A 0)

def innerRank (x : ℕ) := if x ≤ u.cut then u.cut-x else x-u.width

theorem inner_decode {x : Vertex} (hs : x.side = true) (fit : x.fits u) :
    innerRank u (x.label u) = x.rank := by
  obtain ⟨s,c,i⟩ := x
  change s = true at hs
  subst s
  have := u.positive
  have := u.left
  cases c <;>
    simp [innerRank,Vertex.fits,Vertex.label,Layout.X,Layout.Y,Layout.U,Layout.V,
      Layout.cut,Layout.width] at fit ⊢
  all_goals omega

namespace Initial

variable {m K J B E h g M : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g M)

def planted (i : Fin m) : Edge := leg u (I.special i false,I.special i true)

variable (legal : ∀ i ∈ I.extras, Legal u (I.special i false,I.special i true))

include legal

theorem planted_length :
    ((I.extras.map (I.planted u)).map gap).Perm ((range I.d).map Nat.succ) := by
  obtain ⟨_,pl⟩ := I.inner.exceptions
  have eq := (I.extras_perm.map Prod.snd).trans pl.lengths
  rw [map_map] at eq ⊢
  apply Perm.trans (Perm.of_eq _) eq
  apply map_congr_left
  intro i hi
  have pos := (pl.lengths_pos (I.ex_mem (I.mem_extras.mp hi))).1
  change gap (I.planted u i) = (I.ex i).2
  rw [planted,legal_gap (legal i hi),I.special_paid hi]
  change (I.ex i).2-1+1 = (I.ex i).2
  omega

theorem planted_matching (hg : 0 < g) :
    ((I.extras.map (I.planted u)).flatMap fun e => [e.1,e.2]).Nodup := by
  obtain ⟨_,pl⟩ := I.inner.exceptions
  have nd := (Tracks.tips_pair hg (fun _ hx => (pl.lengths_pos hx).1) pl.between).nd
  have h := (I.extras_perm.symm.flatMap_right _).nodup nd
  apply Nodup.of_map (innerRank u)
  rw [flatMap_map,map_flatMap]
  rw [flatMap_map] at h
  refine Eq.mpr (congrArg List.Nodup (flatMap_congr ?_)) h
  intro i hi
  have he := legal i hi
  change [(innerRank u ((I.special i false).label u)),innerRank u ((I.special i true).label u)] =
    tips (b₀ I.d I.l) (I.ex i)
  rw [inner_decode u (x := I.special i false) rfl he.start,
    inner_decode u (x := I.special i true) rfl he.finish]
  simp [special,exRank,tips]

#print axioms planted_length
#print axioms planted_matching

end Initial
end Cut.Join.Grid
