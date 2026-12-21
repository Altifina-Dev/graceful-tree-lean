import Cut.MixRepairPacket
import Mathlib.Data.List.Perm.Subperm

/-!
Repair all central omissions simultaneously. There is no lower
bound on the number of terminals. The fresh-port hypothesis only
tests families of at most 24 signed translates.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

variable {path : Bool} {K : ℤ} {s : ℕ} {S : Pot} {ok : Admissible}
  {term : Orders} {intact : List Port}

theorem stow {A : List Pot}
    (avail : ∀ e ∈ edges path, ∀ x, ok e x → Within (6*K) x → (e,x) ∈ intact)
    (clean : ∀ e ∈ edges path, (A.map (read e)).Nodup)
    (live : ∀ e ∈ edges path, ∀ x ∈ A.map (read e), ok e x ∧ Within (6*K) x) :
    ∃ B : List Pot, ∀ e ∈ edges path, ((packets path K intact).map (read e)).Perm
      (A.map (read e) ++ B.map (read e)) := by
  let used := A.flatMap (ports path)
  have rearrange := list_ports path A
  have nd : used.Nodup :=
    rearrange.symm.nodup (nodup_collect (xs := fun d => A.map (read d)) (edges_nodup path) clean)
  have sub : used ⊆ intact := by
    rintro ⟨e,x⟩ hx
    obtain ⟨he,hx⟩ := mem_collect.mp (rearrange.subset hx)
    exact avail e he x (live e he x hx).1 (live e he x hx).2
  obtain ⟨z,p,hz⟩ := subperm_iff.mp (subperm_of_subset nd sub)
  obtain ⟨unused,q⟩ := hz.exists_perm_append
  have split : intact.Perm (used ++ unused) := p.symm.trans q
  obtain ⟨B,h⟩ := release_many path K A
  refine ⟨B ++ packets path K unused,fun e he => ?_⟩
  refine ((split.flatMap_right (packetAt path K)).map (read e)).trans ?_
  rw [flatMap_append,map_append,map_append,← append_assoc]
  exact (h _ he).append_right _

theorem terminal (hk : 10 ≤ K) (h : Rich (6*s+3) K (edges path) ok)
    (bal : Balanced path term s S) (small : Small path K term)
    (avail : ∀ e ∈ edges path, ∀ x, ok e x → Within (6*K) x → (e,x) ∈ intact) :
    ∃ fs : List Pot, ∀ e ∈ edges path, (fs.map (read e)).Perm
      (term e ++ (packets path K intact).map (read e)) := by
  obtain ⟨fs,A,B,work⟩ := rotate_terminals hk h bal small
  obtain ⟨C,p⟩ := stow (A := A) avail (fun e he => (work e he).2.1)
    (fun e he => (work e he).2.2)
  refine ⟨(fs ++ B) ++ C,fun e he => ?_⟩
  rw [map_append]
  refine ((work _ he).1.append_right _).trans ?_
  rw [append_assoc]
  exact (p _ he).symm.append_left _

theorem terminal_intact (hk : 10 ≤ K)
    (h : Rich (6*s+3) K (edges path) (fun e x => (e,x) ∈ intact))
    (bal : Balanced path term s S) (small : Small path K term) :
    ∃ fs : List Pot, ∀ e ∈ edges path, (fs.map (read e)).Perm
      (term e ++ (packets path K intact).map (read e)) :=
  terminal hk h bal small (fun _ _ _ hit _ => hit)

#print axioms terminal
#print axioms terminal_intact

end Cut.MixRepair
