import Cut.SlicePath
import Cut.Boundary

/-!
For every vertex outside the closed set, record its unique old
neighbor when it has one. Orient edges inside the remaining set
by the bipartition. These two lists give the remaining edge costs.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh BalanceDepth
open Boundary (vertices relative mem_vertices)
open scoped Classical

variable {V : Type*}

abbrev Out (H : Finset V) := {v : V // v ∉ H}

noncomputable def earlier (R : Rooting V) (H : Finset V) (x : Out H) : Option V :=
  if h : (near R H x.val).Nonempty then some h.choose else none

noncomputable def direct (R : Rooting V) (H : Finset V) (χ : V → Bool) [Fintype V] :=
  (univ : Finset (Out H × Out H)).filter (fun z =>
    χ z.1.val = false ∧ χ z.2.val = true ∧ R.graph.Adj z.1.val z.2.val)

variable {R : Rooting V} {H : Finset V} {χ : V → Bool}

theorem mem_earlier (p : Closed R H) (x : Out H) (v : V) :
    v ∈ (earlier R H x).toList ↔ v ∈ near R H x.val := by
  unfold earlier
  split
  next h =>
    simp only [Option.toList_some,List.mem_singleton]
    exact ⟨fun e => e.symm ▸ h.choose_spec,fun e => one_neighbor p x.property e h.choose_spec⟩
  next h =>
    simp only [Option.toList_none,List.not_mem_nil,false_iff]
    exact fun m => h ⟨v,m⟩

variable [Fintype V]

theorem mem_direct {x y : Out H} :
    (x,y) ∈ direct R H χ ↔
      χ x.val = false ∧ χ y.val = true ∧ R.graph.Adj x.val y.val := by simp [direct]

noncomputable def links (R : Rooting V) (H : Finset V) :=
  (vertices (Out H)).flatMap (fun x => (earlier R H x).toList.map (Prod.mk x.val))

noncomputable def pairs (R : Rooting V) (H : Finset V) (χ : V → Bool) :=
  links R H ++ (direct R H χ).toList.map (fun p => (p.1.val,p.2.val))

theorem mem_links (p : Closed R H) (x y : V) :
    (x,y) ∈ links R H ↔ x ∉ H ∧ y ∈ H ∧ R.graph.Adj x y := by
  simp only [links,List.mem_flatMap,mem_vertices,true_and,List.mem_map,mem_earlier p,
    mem_near,Prod.mk.injEq]
  constructor
  · rintro ⟨z,u,h,rfl,rfl⟩
    exact ⟨z.property,h⟩
  rintro ⟨no,m,e⟩
  exact ⟨⟨x,no⟩,y,⟨m,e⟩,rfl,rfl⟩

theorem mem_pairs (p : Closed R H) (χ : V → Bool) (x y : V) :
    (x,y) ∈ pairs R H χ ↔ x ∉ H ∧ R.graph.Adj x y ∧
      (y ∈ H ∨ (χ x = false ∧ χ y = true)) := by
  rw [pairs,List.mem_append,mem_links p,List.mem_map]
  constructor
  · rintro (⟨a,b,c⟩|⟨⟨i,j⟩,d,e⟩)
    · exact ⟨a,c,.inl b⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨u,v,w⟩ := mem_direct.mp (mem_toList.mp d)
    exact ⟨i.property,w,.inr ⟨u,v⟩⟩
  rintro ⟨u,v,w⟩
  by_cases a : y ∈ H
  · exact .inl ⟨u,a,v⟩
  exact .inr ⟨(⟨x,u⟩,⟨y,a⟩),mem_toList.mpr
    (mem_direct.mpr ⟨(w.resolve_left a).1,(w.resolve_left a).2,v⟩),rfl⟩

end Cut.Slice
