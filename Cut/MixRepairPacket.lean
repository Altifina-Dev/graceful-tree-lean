import Cut.MixRepairBorrow

/-!
Packets in the shifted coordinates of the reserve. Release a row
of requested ports by transposing the packet array, and translate
the result back to the original displacement coordinates.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

def actions (path : Bool) := if path then Rotation.even else symmetric
def up (K : ℤ) (f : Pot) : Pot := fun a => 100*K*shift a + f a
def down (K : ℤ) (f : Pot) : Pot := fun a => f a - 100*K*shift a

def packetAt (path : Bool) (K : ℤ) (z : Port) :=
  (packet (actions path) base (100*K*read z.1 shift + z.2)).map (down K)

def packets (path : Bool) (K : ℤ) (zs : List Port) := zs.flatMap (packetAt path K)

def ports (path : Bool) (f : Pot) := (edges path).map (fun e => (e,read e f))

theorem read_up (e : Edge) (K : ℤ) (f : Pot) :
    read e (up K f) = 100*K*read e shift + read e f := by
  simp only [Rotation.read,col,up]
  ring

theorem read_down (e : Edge) (K : ℤ) (f : Pot) :
    read e (down K f) = read e f - 100*K*read e shift := by
  simp only [Rotation.read,col,down]
  ring

theorem packets_row (path : Bool) (K : ℤ) (f : Pot) :
    packets path K (ports path f) =
      (issue (edges path) (actions path) (up K f) base).map (down K) := by
  simp only [packets,ports,issue,flatMap_map,map_flatMap,packetAt,read_up]

theorem release_row (path : Bool) (K : ℤ) (f : Pot) :
    ∃ B : List Pot, ∀ e ∈ edges path, ((packets path K (ports path f)).map (read e)).Perm
      (read e f :: B.map (read e)) := by
  have work : ∃ B : List Pot, ∀ e ∈ edges path,
      ((issue (edges path) (actions path) (up K f) base).map (read e)).Perm
        (read e (up K f) :: B.map (read e)) := by
    cases path
    · exact three_release _
    · exact six_release _
  obtain ⟨B,h⟩ := work
  refine ⟨B.map (down K),fun e he => ?_⟩
  have ok := (h e he).map (· - 100*K*read e shift)
  rw [packets_row]
  simpa only [map_map,map_cons,Function.comp_def,read_down,read_up,add_sub_cancel_left] using ok

theorem release_many (path : Bool) (K : ℤ) (A : List Pot) :
    ∃ B : List Pot, ∀ e ∈ edges path,
      ((packets path K (A.flatMap (ports path))).map (read e)).Perm
        (A.map (read e) ++ B.map (read e)) := by
  induction A with
  | nil => exact ⟨[],fun _ _ => Perm.refl _⟩
  | cons f A ih =>
    obtain ⟨B,work⟩ := ih
    obtain ⟨C,row⟩ := release_row path K f
    refine ⟨C ++ B,fun e he => ?_⟩
    rw [flatMap_cons,packets,flatMap_append,map_append,map_append,map_cons]
    refine ((row e he).append (work e he)).trans ?_
    rw [cons_append,cons_append]
    exact (perm_append_comm_assoc ..).cons _

theorem list_ports (path : Bool) (A : List Pot) :
    (A.flatMap (ports path)).Perm (collect (edges path) (fun d => A.map (read d))) := by
  have h := transpose A (edges path) (fun f e => [(e,read e f)])
  simpa only [collect,tagged,map_map,Function.comp_def,← map_eq_flatMap] using h

theorem nodup_collect {es : List Edge} {xs : Orders} (nd : es.Nodup)
    (clean : ∀ e ∈ es, (xs e).Nodup) : (collect es xs).Nodup := by
  refine nodup_flatMap.mpr ⟨fun e he => (clean _ he).map (fun _ _ h => congrArg Prod.snd h),?_⟩
  apply nd.imp_of_mem
  intro i j _ _ ne z hi hj
  obtain ⟨x,_,rfl⟩ := mem_map.mp hi
  obtain ⟨y,_,eq⟩ := mem_map.mp hj
  exact ne (congrArg Prod.fst eq.symm)

#print axioms release_many
#print axioms list_ports

end Cut.MixRepair
