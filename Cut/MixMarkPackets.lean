import Cut.MixMarkColumn
import Cut.MixMarkSafe
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

namespace Cut.MixMark
open MixRepair Rotation List

variable {path : Bool} {K M : ℤ}

def allPorts (path : Bool) (K : ℤ) :=
  (edges path).toFinset ×ˢ Finset.Icc (-6*K) (6*K)

theorem mem_allPorts {z : MixRepair.Port} :
    z ∈ allPorts path K ↔ permitted path K z := by
  simp [allPorts,permitted,abs_le,neg_mul]

theorem port_count (path : Bool) (hk : 0 < K) :
    (allPorts path K).card ≤ 6*(12*K.toNat+1) := by
  rw [allPorts,Finset.card_product,Int.card_Icc]
  exact Nat.mul_le_mul ((toFinset_card_le _).trans (edges_le path)) (by omega)

def packetRows (path : Bool) (K M : ℤ) (z : MixRepair.Port) :=
  (packetAt path K z).map (realize path M)

theorem small_packet (path : Bool) (K M : ℤ) (z : MixRepair.Port) :
    (packetRows path K M z).length ≤ 12 := by
  rw [packetRows,length_map]
  exact packet_size _ _ _

theorem packets_ok (hk : 0 < K) (fit : 10^12*K ≤ M) {zs : List MixRepair.Port}
    (nd : zs.Nodup) (valid : ∀ z ∈ zs, permitted path K z) :
    Safe path M (inventory path (zs.flatMap (packetRows path K M))) := by
  have large : 10000 ≤ M := by omega
  have cols := safe_columns (path := path) (os := columns (packets path K zs)) large
    (fun _ he => column hk fit he nd valid)
  have ok := cols.perm (inventory_realize path M (packets path K zs)).symm
  simpa only [packets,map_flatMap,packetRows,Function.comp_def] using ok

theorem one_packet (hk : 0 < K) (fit : 10^12*K ≤ M) (z : ↥(allPorts path K)) :
    Safe path M (inventory path (packetRows path K M z.val)) := by
  have valid : permitted path K z.val := mem_allPorts.mp z.property
  simpa using packets_ok (path := path) hk fit (zs := [z.val]) (by simp) (by simpa using valid)

theorem separate_packets (hk : 0 < K) (fit : 10^12*K ≤ M)
    (z w : ↥(allPorts path K)) (ne : z ≠ w) :
    Disjoint (useAll path (inventory path (packetRows path K M z.val)))
      (useAll path (inventory path (packetRows path K M w.val))) := by
  have a : permitted path K z.val := mem_allPorts.mp z.property
  have b : permitted path K w.val := mem_allPorts.mp w.property
  have nd : z.val ≠ w.val := fun e => ne (Subtype.ext e)
  have ok := packets_ok (path := path) hk fit (zs := [z.val,w.val]) (by simpa using nd)
    (by simpa using And.intro a b)
  simp only [flatMap_cons,flatMap_nil,append_nil,inventory,flatMap_append] at ok
  exact ok.separate

#print axioms separate_packets
#print axioms one_packet

end Cut.MixMark
