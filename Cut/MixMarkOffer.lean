import Cut.MixMarkLibrary
import Cut.MixMarkMarginals

/-!
The expected marks use the very same row measure as the signed
correction. Every allowed individual label and length, and every
allowed leaf anchor, occurs among the offers.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu MixDiffuse Pick
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

theorem legal (i : p.Batch) : Legal path M (p.pool.store.assets i) := by
  have hk := p.scale.size
  have hm := p.scale.small
  cases i with
  | inl t =>
    have h := candidate_valid (path := path) hk (M := M) (by omega)
      t.1.property (p.lib.sub _ t.1.property t.2.property)
    change Legal path M (inventory path [candidate path M t.1.val t.2.val])
    simpa only [inventory,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h
  | inr z => exact (one_packet (by omega) hm z).legal

theorem single_offer {a : Asset} (allow : a.Allowed path M) (one : Initial path a) :
    ∃ i, a ∈ p.pool.store.book.goods i := by
  have hk := p.scale.size
  have hm := p.scale.small
  let z := single path M a
  have mem : z ∈ (system path M K).tags := tag_single (by omega) allow one
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (p.seeds z).card by rw [p.lib.size z mem]; decide)
  let t : p.OrdinaryIndex := ⟨⟨z,mem⟩,⟨s,hs⟩⟩
  refine ⟨.inl t,List.mem_toFinset.mpr ?_⟩
  change a ∈ inventory path [candidate path M z s]
  have h := (candidate_assets M s (mem_tags.mp (show z ∈ tags path M from mem)).1).symm
  have e : actual path M z = a := actual_single allow one
  exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,h.subset (List.mem_cons.mpr (.inl e.symm))⟩

abbrev State := p.pool.State c

def menu := p.pool.store.book.laws c

def mark := p.pool.store.book.marked c

theorem expectation (z : MixWeight.Tuple path → ℝ) (y : Asset) :
    (reserve p.pool.store (c.θ+c.ψ) z).rows
      (fun r => ((r.assets path).map (fun x => hit (y = x))).sum) =
      prob (menus (p.menu c)) (p.mark c y) :=
  (rekey (matched p.pool.store c (z := z) p.legal y).symm).symm

theorem mark_sets {n : ℕ} (t : Finset Asset) (s : t.card ≤ n)
    (compatible : Dict.Compatible t (claim path))
    (allowed : ∀ a ∈ t, a.Allowed path M ∧ Initial path a) :
    c.ψ^n ≤ prob (menus (p.menu c)) (fun x => ∀ y ∈ t, p.mark c y x) :=
  reindex (p.pool.store.book.marks c t s compatible fun a m =>
    p.single_offer (allowed a m).1 (allowed a m).2)

#print axioms mark_sets
#print axioms expectation

end
end Cut.MixMark.Library
