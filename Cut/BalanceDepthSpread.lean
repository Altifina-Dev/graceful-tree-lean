import Cut.BalanceDepthRows
import Cut.BalanceDepthAllot
import Cut.BalanceDepthBins

/-! The twelve counts by lane and phase suffice to describe a block. -/

namespace Cut.BalanceDepth

open Finset

def roundoff (L j : ℕ) := 3 * overhead (Lane × Phase) (capacity L) j

namespace Frame

variable {V : Type*} {C : Type*} {f : Frame V C} {S : ℤ} {L j : ℕ}

def phase (f : Frame V C) : Row V → Phase
  | .single x .. => some (f.side x)
  | .internal .. => none

def owner (f : Frame V C) (r : Row V) := f.block r.first

def bucket (f : Frame V C) (b : C → Fin j) (r : Row V) :=
  bin (f.phase r) (b (f.owner r))

variable [DecidableEq V] [Fintype V] [DecidableEq C]

private noncomputable def piece (f : Frame V C) (l : Lane) (k : Phase) :=
  (f.demands l).toFinset.filter (fun r => f.phase r = k)

private noncomputable def blocks (f : Frame V C) := univ.image f.block

private theorem pieces (u : f.Good S L) (pos : 0 < j) :
    ∃ b : C → Fin j, ∀ (l : Lane) (k : Phase) (i : Fin j),
    j * ((f.piece l k).filter (fun r => b (f.owner r) = i)).card ≤
      (f.piece l k).card + overhead (Lane × Phase) (capacity L) j := by
  let w (c : C) (a : Lane × Phase) :=
    ((f.piece a.1 a.2).filter (fun r => f.owner r = c)).card
  have le (c : C) (a : Lane × Phase) : w c a ≤ capacity L := by
    refine le_trans ?_ ((List.toFinset_card_le _).trans (u.local_size c))
    apply card_le_card
    intro r hr
    simp only [piece,demands,mem_filter,List.mem_toFinset,List.mem_filter] at hr
    exact List.mem_toFinset.mpr (mem_local.mpr ⟨hr.1.1.1,hr.2⟩)
  let weight (c : C) (a : Lane × Phase) : Fin (capacity L + 1) :=
    ⟨w c a,Nat.lt_succ_of_le (le c a)⟩
  obtain ⟨b,hb⟩ := allot f.blocks weight pos
  refine ⟨b,fun l k i => ?_⟩
  have eq (s : Finset C) :
      ∑ c ∈ s, (weight c (l,k)).val =
        ((f.piece l k).filter (fun r => f.owner r ∈ s)).card :=
    sum_card_fiberwise_eq_card_filter (f.piece l k) s f.owner
  have all (r : Row V) : f.owner r ∈ f.blocks := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have p := hb (l,k) i
  rw [eq,eq] at p
  simpa [all] using p

theorem Good.distribute (u : f.Good S L) (pos : 0 < j) :
    ∃ b : C → Fin j, ∀ (l : Lane) (i : Fin j),
      j * ((f.demands l).toFinset.filter (fun r => f.bucket b r = i)).card ≤
        (f.demands l).length + roundoff L j := by
  obtain ⟨b,hb⟩ := pieces u pos
  refine ⟨b,fun l i => ?_⟩
  let s := (f.demands l).toFinset
  let t := s.filter (fun r => f.bucket b r = i)
  have per (k : Phase) :
      j * (t.filter (fun r => f.phase r = k)).card ≤
        (s.filter (fun r => f.phase r = k)).card + overhead (Lane × Phase) (capacity L) j := by
    obtain ⟨q,hq⟩ := bin_onto k i
    have eq : t.filter (fun r => f.phase r = k) =
        (f.piece l k).filter (fun r => b (f.owner r) = q) := by
      ext r
      simp only [t,s,piece,bucket,mem_filter,← hq]
      constructor
      · rintro ⟨⟨a,e⟩,m⟩
        rw [m] at e
        exact ⟨⟨a,m⟩,bin_inj k e⟩
      · rintro ⟨⟨a,m⟩,e⟩
        exact ⟨⟨a,by rw [m,e]⟩,m⟩
    rw [eq]
    exact hb l k q
  have count (z : Finset (Row V)) : ∑ k : Phase, (z.filter (fun r => f.phase r = k)).card =
      z.card := (card_eq_sum_card_fiberwise (f := f.phase) (t := univ)
      (fun r _ => mem_univ _)).symm
  have h := sum_le_sum (s := univ) (fun k _ => per k)
  rw [← mul_sum,count,sum_add_distrib,count,sum_const,nsmul_eq_mul,Nat.cast_id,
    show (univ : Finset Phase).card = 3 by simp [Phase],show s.card = (f.demands l).length
      from List.toFinset_card_of_nodup (u.nodup.filter _)] at h
  exact h

#print axioms Good.distribute

end Frame
end Cut.BalanceDepth
