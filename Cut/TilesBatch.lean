import Cut.TilesPackets

/-! Simultaneous release of any compatible family of central requests.
The available packets may already have been restricted to a subfamily.
The rows outside the selected packets are unchanged. -/

namespace Cut.Tiles
open List

def Central (h : ℕ) (a : Row) := ∀ c : Fin 3, |col c a| < (h : ℤ)
def Distinct (L : List Row) := ∀ c : Fin 3, (L.map (col c)).Nodup

variable {h : ℕ} {a : Row} {L Q : List Row}

theorem three_nodup (ha : Central h a) : (takeThree h a).Nodup := by
  have hx : |a.x| < (h : ℤ) := ha 0
  have hy : |a.y| < (h : ℤ) := ha 1
  have hz : |a.z| < (h : ℤ) := ha 2
  simp [takeThree,packet_unique hx hy,packet_unique hx hz,packet_unique hy hz]

theorem batch_nodup (hc : ∀ a ∈ Q, Central h a) (hd : Distinct Q) :
    (Q.flatMap (takeThree h)).Nodup := by
  induction Q with
  | nil => exact nodup_nil
  | cons a Q ih =>
    have head := hc a (mem_cons_self ..)
    have tail (u) (hu : u ∈ Q) := hc u (mem_cons_of_mem _ hu)
    have dist (c) := nodup_cons.mp (hd c)
    rw [flatMap_cons]
    refine (three_nodup head).append (ih tail (fun c => (dist c).2)) ?_
    intro b hb h'
    obtain ⟨c,rfl⟩ := takeThree_mem.mp hb
    obtain ⟨a',ha',he⟩ := mem_flatMap.mp h'
    obtain ⟨d,e⟩ := takeThree_mem.mp he
    obtain ⟨rfl,f⟩ := (packet_unique (tail a' ha' d) (head c)).mp e
    exact (dist d).1 (mem_map.mpr ⟨a',ha',f⟩)

theorem split_packets (hs : Q ⊆ L) (hd : Q.Nodup) : ∃ T : List Row, L.Perm (Q ++ T) := by
  induction Q generalizing L with
  | nil => exact ⟨L,Perm.refl _⟩
  | cons a Q ih =>
    obtain ⟨hn,hd⟩ := nodup_cons.mp hd
    have sub : Q ⊆ L.erase a := by
      intro b hb
      exact (mem_erase_of_ne (show b ≠ a from fun e => hn (e ▸ hb))).mpr
        (hs (mem_cons_of_mem _ hb))
    obtain ⟨T,ht⟩ := ih sub hd
    exact ⟨T,(perm_cons_erase (hs (mem_cons_self ..))).trans (ht.cons a)⟩

theorem batch_columns (h : ℕ) (Q : List Row) (c : Fin 3) :
    ((Q.flatMap (takeThree h)).map (col c)).Perm
      (Q.map (col c) ++ (Q.flatMap (leaveTwo h)).map (col c)) := by
  induction Q with
  | nil => exact Perm.refl _
  | cons a Q ih =>
    rw [flatMap_cons,flatMap_cons,map_append,map_append,map_cons]
    refine ((packet_release h a c).append ih).trans ?_
    rw [cons_append,cons_append,← append_assoc,← append_assoc]
    exact (perm_append_comm.append_right _).cons _

theorem batch_length (h : ℕ) (Q : List Row) :
    (Q.flatMap (takeThree h)).length = 3*Q.length ∧
      (Q.flatMap (leaveTwo h)).length = 2*Q.length := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    rw [flatMap_cons,flatMap_cons,length_append,length_append,ih.1,ih.2,length_cons]
    have h₁ : (takeThree h a).length = 3 := rfl
    have h₂ : (leaveTwo h a).length = 2 := rfl
    omega

/-- Release zero-sum rows from available central packets. Each old
column is a permutation of the released and remaining entries together.
No ordering, divisibility or minimum-density hypothesis is used. -/
theorem release (hL : ∀ a ∈ L, a.Balanced) (hd : Distinct Q)
    (hc : ∀ a ∈ Q, Central h a) (hz : ∀ a ∈ Q, a.Balanced)
    (avail : ∀ a ∈ Q, ∀ c, packet h c (col c a) ∈ L) :
    ∃ T : List Row, L.Perm (Q.flatMap (takeThree h) ++ T) ∧
      (∀ a ∈ Q.flatMap (leaveTwo h) ++ T, a.Balanced) ∧
      ∀ c, (L.map (col c)).Perm
        ((Q ++ (Q.flatMap (leaveTwo h) ++ T)).map (col c)) := by
  have sub : Q.flatMap (takeThree h) ⊆ L := by
    intro b hb
    obtain ⟨a,ha,he⟩ := mem_flatMap.mp hb
    obtain ⟨c,rfl⟩ := takeThree_mem.mp he
    exact avail a ha c
  obtain ⟨T,hT⟩ := split_packets sub (batch_nodup hc hd)
  refine ⟨T,hT,?_,?_⟩
  · intro b hb
    rcases mem_append.mp hb with hu | hu
    · obtain ⟨a,ha,he⟩ := mem_flatMap.mp hu
      exact leaveTwo_total h (hz a ha) he
    · exact hL _ (hT.mem_iff.mpr (mem_append_right _ hu))
  · intro c
    refine (hT.map (col c)).trans ?_
    rw [map_append,map_append,map_append,← append_assoc]
    exact (batch_columns h Q c).append_right _

theorem matching_release (r : ℕ) (hd : Distinct Q) (hc : ∀ a ∈ Q, Central h a)
    (hz : ∀ a ∈ Q, a.Balanced) :
    ∃ R : List Row, (∀ a ∈ R, a.Balanced) ∧
      ∀ c, ((matching h r).map (col c)).Perm ((Q ++ R).map (col c)) := by
  obtain ⟨T,_,hb,he⟩ := release (L := matching h r) (fun _ => matching_total)
    hd hc hz (fun a ha c => packet_mem r c (hc a ha c))
  exact ⟨_,hb,he⟩

#print axioms release
#print axioms matching_release

end Cut.Tiles
