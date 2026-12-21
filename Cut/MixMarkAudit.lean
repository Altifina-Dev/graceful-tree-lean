import Cut.MixMarkBonus
import Cut.MixMarkTests
import Cut.MixRepairEdit

/-!
Only the size of the smaller set of offers and two kinds of
repair counts are needed to certify the reserve.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

def Tracks {X : Type*} (p : Pick.Law X) (s : Finset (X → ℝ)) (ε : ℝ) (x : X) :=
  ∀ f ∈ s, |f x - p.avg f| ≤ ε

def Sensitivity (r : ℕ) := degree (width r)*24

theorem tally_eq {J A : Type*} [DecidableEq A] (u : Finset J)
    (f : J → Finset A) (s : Finset A) :
    tally u f s = ((u.filter (fun j => f j ⊆ s)).card:ℝ) := by
  unfold tally
  exact congrArg (fun t : Finset J => (t.card:ℝ)) (by ext; simp)

theorem Narrow.stable {I O J A : Type*} [dec : DecidableEq A] {d h : ℕ}
    {s : (I → O) → Finset A} {f : J → Finset A}
    {u : Finset J} (hs : Narrow d s) (load : ∀ z, Dict.load u f z ≤ h) :
    Stable (d*h) (fun x => tally u f (s x)) := by
  apply hs.tally_stable
  rw [Subsingleton.elim dec (fun a b => Classical.propDecidable (a = b))] at load
  exact load

namespace Library
variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

def inspect (q : Probe) (x : p.State c) :=
  tally (tests path M K q) (ask path M q) (p.whole c x)

def certify (C : Finset Rotation.Fresh.Test) (x : p.State c) :=
  tally (slotSet K) (query C) (p.active c x)

def audit := insert (p.countExtra c)
  (((probes path M).image (p.inspect c)) ∪ ((scripts path K).image (p.certify c)))

theorem audit_size : (p.audit c).card ≤
    100*M.toNat^2 + (200*K.toNat)^24 + 1 := by
  have hk := p.scale.size
  have hm := p.scale.small
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) 1)
  exact Nat.add_le_add (card_image_le.trans (probes_size path (by omega)))
    (card_image_le.trans (scripts_size path (by omega)))

theorem stable_audit : ∀ F ∈ p.audit c, Stable (Sensitivity r) F := by
  intro F hF
  have hk := p.scale.size
  have hm : 100*K ≤ M := by have := p.scale.small; omega
  rcases mem_insert.mp hF with rfl|h
  · intro i x y g
    refine (p.extra_stable c i x y g).trans (Nat.cast_le.mpr ?_)
    unfold Sensitivity
    omega
  rcases mem_union.mp h with h|h
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    apply (p.whole_narrow c).stable (h := 24)
    intro z
    refine le_trans (b := 1) (card_le_one.mpr ?_) (by decide)
    intro i hi j hj
    obtain ⟨ti,mi⟩ := mem_filter.mp hi
    obtain ⟨tj,mj⟩ := mem_filter.mp hj
    exact ask_injective hk hm hq ti tj mi mj
  obtain ⟨C,hC,rfl⟩ := mem_image.mp h
  exact (p.active_narrow c).stable (query_load (by omega) hC _)

#print axioms audit_size
#print axioms stable_audit

end Library
end
end Cut.MixMark
