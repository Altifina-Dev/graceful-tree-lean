import Cut.MixCloseToken

/-!
Record one result in each selected component. Reads of that
result outside its own component are irrelevant. In particular
the pending flag for a window belongs to the component
containing its first vertex.
-/

namespace Cut.MixClose
open MixRepair Finset
open MixPlace (need Choice Setting)
open MixWeight (Result Edge)
open scoped Classical
noncomputable section

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}

structure Picks (P : MixWeight.Plan V J C W path) where
  kept : Finset C
  data : C → Result V W

namespace Picks
variable {P : MixWeight.Plan V J C W path} (t : Picks P)

def label (x : V) := (t.data (P.L.comp x)).label x

def Live (x : V) := P.L.comp x ∈ t.kept ∧ P.U.Live (t.data (P.L.comp x)).pending x

def Paid (g : Edge V) :=
  g ∈ P.s ∧ P.L.comp g.left ∈ t.kept ∧ P.U.Paid (t.data (P.L.comp g.left)).pending g

def Wait (w : W) :=
  P.L.comp (P.first w) ∈ t.kept ∧ (t.data (P.L.comp (P.first w))).pending w = true

def asks (M : ℕ) (zero : Bool) (i : C) := need P M zero i (t.data i)

structure Valid (M : ℕ) (zero : Bool) (marked : Finset Asset) : Prop where
  range : P.d.H = M+1
  safe : MixMark.Safe path M marked.toList
  legal : ∀ i ∈ t.kept, P.Legal (t.data i)
  screen : ∀ i ∈ t.kept, P.Screen i (t.data i)
  admit : ∀ i ∈ t.kept, Admitted path M zero marked (t.asks M zero i)
  apart : ∀ i ∈ t.kept, ∀ j ∈ t.kept, i ≠ j → Disjoint (t.asks M zero i) (t.asks M zero j)

variable [DecidableEq C]

def fromList (P : MixWeight.Plan V J C W path) (l : List (Choice V C W)) : Picks P where
  kept := (l.map Sigma.fst).toFinset
  data i := if h : ∃ z, (⟨i,z⟩ : Choice V C W) ∈ l then h.choose
    else ⟨fun _ => 0,fun _ => false⟩

theorem mem_kept {l : List (Choice V C W)} {i : C} :
    i ∈ (fromList P l).kept ↔ ∃ z, (⟨i,z⟩ : Choice V C W) ∈ l := by
  rw [fromList,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨j,z⟩,m,rfl⟩
    exact ⟨z,m⟩
  rintro ⟨z,m⟩
  exact ⟨_,m,rfl⟩

theorem data_mem {l : List (Choice V C W)} {i : C} (m : i ∈ (fromList P l).kept) :
    (⟨i,(fromList P l).data i⟩ : Choice V C W) ∈ l := by
  have ex := mem_kept.mp m
  simp only [fromList,dif_pos ex]
  exact ex.choose_spec

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C]
  {S : Type*} [Fintype S] {M D : ℕ} {marked : Finset Asset} {l : List (Choice V C W)}

theorem reading {s : Setting P S M D} (ok : s.sheet.Good s.zero marked l)
    {e f : Choice V C W} (he : e ∈ l) (hf : f ∈ l) :
    e = f ∨ (e.1 ≠ f.1 ∧ Disjoint (need P M s.zero e.1 e.2) (need P M s.zero f.1 f.2)) := by
  let R (e f : Choice V C W) := e = f ∨ (e.1 ≠ f.1 ∧ Disjoint
    (need P M s.zero e.1 e.2) (need P M s.zero f.1 f.2))
  have a : l.Pairwise R := ok.2.imp fun {_ _} g => .inr g
  have sym : Symmetric R := by
    rintro e f (m|⟨d,k⟩)
    · exact .inl m.symm
    exact .inr ⟨d.symm,k.symm⟩
  exact a.forall_of_forall sym (fun _ _ => .inl rfl) he hf

theorem data_eq {s : Setting P S M D} (ok : s.sheet.Good s.zero marked l)
    {e : Choice V C W} (he : e ∈ l) : (fromList P l).data e.1 = e.2 := by
  have h : e.1 ∈ (fromList P l).kept := mem_kept.mpr ⟨e.2,he⟩
  have eq := (reading ok (data_mem h) he).resolve_right (fun k => k.1 rfl)
  exact congrArg (fun x : Choice V C W => x.2) eq

theorem valid {s : Setting P S M D} (ok : s.sheet.Good s.zero marked l)
    (safe : MixMark.Safe path M marked.toList) : (fromList P l).Valid M s.zero marked := by
  have row (i) (m : i ∈ (fromList P l).kept) :
      (fromList P l).data i ∈ P.rows i := (s.mem_sheet.mp (ok.1 _ (data_mem m)).1).1
  refine ⟨s.range,safe,fun i m => P.row_legal (row i m),
    fun i m => (P.mem_rows.mp (row i m)).2,fun _ m => (ok.1 _ (data_mem m)).2,?_⟩
  intro i hi j hj ne
  exact ((reading ok (data_mem hi) (data_mem hj)).resolve_left
    (fun e => ne (congrArg Sigma.fst e))).2

#print axioms valid

end Picks
end
end Cut.MixClose
