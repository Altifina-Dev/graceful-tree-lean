import Cut.MixDiffuseFits
import Cut.MixMarkJoint
import Cut.MixRepairDense

/-!
For each window size choose the sparse dictionary, then adjoin
all central packets. The rate bound and every local incidence
bound can be fixed before the tree size is known.
-/

namespace Cut.MixMark
open MixRepair MixMenu MixDiffuse MixWeight
open scoped Classical
noncomputable section

def ratio := 2*10^12
def visitsBound (r : ℕ) := 700*(24000*r)*18+1+50*12
def incidence (r : ℕ) := 7+visitsBound r+84
def width (r : ℕ) := Store.volume (incidence r)

structure Scale (M K : ℤ) (r : ℕ) : Prop where
  size : 100000 ≤ K
  small : 10^12*K ≤ M
  enough : M.toNat ≤ r*K.toNat
  large : 802*(24000*r) ≤ M.toNat

theorem standard {M : ℤ} (h : 10^21 ≤ M) : Scale M (M / 10^12) ratio := by
  unfold ratio
  constructor <;> omega

variable {path : Bool} {M K : ℤ} {r : ℕ}

structure Library (path : Bool) (M K : ℤ) (r : ℕ) where
  scale : Scale M K r
  seeds : Port → Finset ℤ
  lib : Dict.Library (system path M K) 50 7 (Dict.bound 18 (24000*r) 50 7) seeds
  cost : ∀ a, Dict.degree (tags path M) seeds (system path M K).row a ≤ visitsBound r

theorem choose_library (path : Bool) (h : Scale M K r) :
    Nonempty (Library path M K r) := by
  obtain ⟨seeds,lib,cost,_⟩ :=
    Dict.reserve (dense path h.size (by have := h.small; have := h.size; omega) h.enough) h.large
  exact ⟨⟨h,seeds,lib,cost⟩⟩

namespace Library
variable (p : Library path M K r)

abbrev OrdinaryIndex := Ticket (system path M K) p.seeds
abbrev Batch := p.OrdinaryIndex ⊕ ↥(allPorts path K)

def pool : Pool path (system path M K) p.seeds ↥(allPorts path K) (visitsBound r) where
  ordinary i := candidate path M i.1.val i.2.val
  link _ := rfl
  small := bounded p.lib p.cost
  packet z := packetRows path K M z.val
  len z := small_packet _ _ _ _
  sep := separate_packets (by have := p.scale.size; omega) p.scale.small

theorem count : Fintype.card p.Batch ≤ 1000*M.toNat := by
  change Fintype.card (Ticket (system path M K) p.seeds ⊕ ↥(allPorts path K)) ≤ _
  rw [Fintype.card_sum,number p.lib,Fintype.card_coe]
  have k := p.scale.size
  have m := p.scale.small
  have size := tags_count path (M := M) (by omega)
  have length := port_count path (K := K) (by omega)
  change (tags path M).card*50 + (allPorts path K).card ≤ _
  omega

theorem fit (i : p.Batch) (a : Row) (ha : a ∈ p.pool.store.rows i) :
    Fits path K.toNat (M+1) a := by
  have k := p.scale.size
  have m := p.scale.small
  cases i with
  | inl t =>
    change a ∈ [candidate path M t.1.val t.2.val] at ha
    rw [List.mem_singleton.mp ha]
    exact MixDiffuse.ordinary k (by omega) t.1.property (p.lib.sub _ t.1.property t.2.property)
  | inr z => exact central (by omega) m z ha

theorem weight (c : Rates (width r)) {B : ℝ} (pos : 0 ≤ B)
    (price : (c.θ+c.ψ)*((incidence r:ℝ)*12) ≤ B*amount path K.toNat) :
    ∃ z, (MixDiffuse.reserve p.pool.store (c.θ+c.ψ) z).Valid (M+1) (131072*B) :=
  corrected p.pool.store p.fit (add_nonneg (c.pos.le.trans c.order) c.pos.le) pos price

#print axioms count
#print axioms weight

end Library
end
end Cut.MixMark
