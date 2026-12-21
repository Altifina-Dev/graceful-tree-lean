import Cut.MixCloseGraceful

/-!
Each surviving anchor singles out the row to insert at its
window. No other row loses a label or a fee when it is inserted.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def Unspent {T : Tree} (B : Board T) (xs : List Asset) :=
  (∀ x, Asset.label x ∈ xs → x ∉ B.labels) ∧ (∀ d, Asset.length d ∈ xs → d ∉ B.paid)

variable {T : Tree} {B C : Board T} {path : Bool} {W : Finset (Window T)} {w : Window T}
  {X S M : ℕ} {u : Row} {us : List Row} {xs : List Asset}

theorem mem_supplied {x : ℤ} : x ∈ supplied xs ↔ Asset.label x ∈ xs := by
  induction xs with
  | nil => simp [supplied]
  | cons a xs ih =>
    rw [supplied,List.flatMap_cons,List.mem_append,List.mem_cons,← ih]
    cases a <;> simp [Asset.supplied,supplied]

theorem mem_fee {d : ℤ} : d ∈ fees xs ↔ Asset.length d ∈ xs := by
  induction xs with
  | nil => simp [fees]
  | cons a xs ih =>
    rw [fees,List.flatMap_cons,List.mem_append,List.mem_cons,← ih]
    cases a <;> simp [Asset.lengths,fees]

theorem mem_anchor :
    w.anchor B path ∈ u.assets path ↔
      Asset.anchor u.a (if path then u.b else u.a) = w.anchor B path := by
  cases path <;> simp [Window.anchor,Row.assets,eq_comm]

theorem Unspent.target (B : Board T) (path : Bool) (W : Finset (Window T)) (X S M : ℕ) :
    Unspent B (demand B path W X S M) := by
  simp [Unspent,demand,headList,Window.anchor]
  exact ⟨fun _ h => (mem_sdiff.mp h).2,fun _ h => (mem_sdiff.mp h).2⟩

theorem Unspent.perm {ys : List Asset} (a : Unspent B xs) (p : xs.Perm ys) : Unspent B ys :=
  ⟨fun x m => a.1 x (p.symm.subset m),fun d m => a.2 d (p.symm.subset m)⟩

theorem Unspent.fits (a : Unspent B (u.assets path ++ xs)) (m : w.anchor B path ∈ u.assets path)
    (ok : u.Valid path M) : RowFits B path w u M :=
  ⟨mem_anchor.mp m,ok,fun x hx => a.1 x (List.mem_append_left _ (mem_supplied.mp hx)),
    fun d hd => a.2 d (List.mem_append_left _ (mem_fee.mp hd))⟩

theorem Unspent.next (a : Unspent B (u.assets path ++ xs)) (p : Filled B C path w u X S M)
    (nd : (u.assets path ++ xs).Nodup) : Unspent C xs := by
  have dis := (List.nodup_append.mp nd).2.2
  constructor
  · intro x hx m
    rw [p.labels] at m
    rcases mem_union.mp m with t|t
    · exact a.1 _ (List.mem_append_right _ hx) t
    exact dis _ (mem_supplied.mp (List.mem_toFinset.mp t)) _ hx rfl
  · intro x hx m
    rw [p.paid] at m
    rcases mem_union.mp m with t|t
    · exact a.2 _ (List.mem_append_right _ hx) t
    exact dis _ (mem_fee.mp (List.mem_toFinset.mp t)) _ hx rfl

theorem Pending.realize (a : Pending B path W) (h : B.Sound X S M)
    (size : T.size = M+S+1) (full : B.P ∪ holes path W = univ)
    (ok : ∀ u ∈ us, u.Valid path M) (nd : (inventory path us).Nodup)
    (free : Unspent B (inventory path us))
    (cover : ∀ w ∈ W, w.anchor B path ∈ inventory path us) : Graceful T.G := by
  induction W using Finset.induction_on generalizing B us with
  | empty => exact h.graceful size (by simpa [holes] using full)
  | @insert w W hw ih =>
    have here := a.waiting w (mem_insert_self ..)
    obtain ⟨u,hu,hit⟩ := List.mem_flatMap.mp (cover w (mem_insert_self ..))
    obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp hu
    have split : us.Perm (u :: (xs ++ ys)) := by rw [e]; exact List.perm_middle
    have p := split.flatMap_right (Row.assets path)
    rw [List.flatMap_cons] at p
    have spare := free.perm p
    obtain ⟨C,c⟩ := fill h here (spare.fits hit (ok u hu))
    have rem := a.shrink (mem_insert_self w W) c.add
    rw [erase_insert hw] at rem
    rw [holes_insert,← union_assoc,← c.add] at full
    have n := p.nodup nd
    refine ih rem c.sound full (fun v hv => ok v (split.symm.subset (List.mem_cons_of_mem u hv)))
      (List.nodup_append.mp n).2.1 (spare.next c n) ?_
    intro v hv
    have old : v ∈ insert w W := mem_insert_of_mem hv
    rw [(a.waiting _ old).anchor_eq c.extendsB]
    refine (List.mem_append.mp (p.subset (cover v old))).resolve_left ?_
    intro other
    have eq := (mem_anchor.mp hit).symm.trans (mem_anchor.mp other)
    exact hw ((a.inj h (mem_insert_self ..) old eq) ▸ hv)

#print axioms Pending.realize

end
end Cut.MixClose
