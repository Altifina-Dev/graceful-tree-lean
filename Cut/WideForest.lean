import Cut.WideRelabel

/-!
Preservation of marked paths under the change in the space between
openings. The available indices certify the range for every mark,
including the two ends of each auxiliary path.
-/

namespace Cut.Join.Layout

open List

variable {k M N n₁ n₂ a A : ℕ} (u : Layout (2*k-1) M n₁ n₂ a 0)
    (size : n₁ + 2*A*(2*k-1) + (n₂ + 2*0*(2*k-1)) = N+1)
    {cs : List Link} {xs ys : List Aux} {stem aux : Paths}

local notation "v" => u.resize size
local notation "f" => u.relabel size
local notation "e" => u.changeEdge size
local notation "g" => u.changePaths size

def MarksFit (k : ℕ) (cs : List Link) (xs ys : List Aux) :=
  ∀ s, available cs (if s then ys else xs) s ⊆ range (2*k-1)

namespace MarksFit

variable (b : MarksFit k cs xs ys)
include b

theorem links {c : Link} (hm : c ∈ cs) : c.left.mark < 2*k-1 ∧ c.right.mark < 2*k-1 := by
  have bound (s : Bool) (x : ℕ) (hx : x ∈ c.marks s) : x < 2*k-1 :=
    mem_range.mp (b s (mem_append_left _ (mem_flatMap.mpr ⟨c,hm,hx⟩)))
  exact ⟨bound c.left.inner _ (mem_append_left _ (by simp [Incidence.marks])),
    bound c.right.inner _ (mem_append_right _ (by simp [Incidence.marks]))⟩

theorem stock_mem {z : Stop} (hz : z ∈ stock xs ys) :
    z.2.first < 2*k-1 ∧ z.2.last < 2*k-1 := by
  have hm : z.2 ∈ (if z.1 then ys else xs) := by
    rcases mem_append.mp hz with h | h <;> obtain ⟨t,ht,rfl⟩ := mem_map.mp h <;> exact ht
  have bound (x : ℕ) (hx : x ∈ z.2.marks) : x < 2*k-1 :=
    mem_range.mp (b z.1 (mem_append_right _ (mem_flatMap.mpr ⟨_,hm,hx⟩)))
  exact ⟨bound _ (by simp [Aux.marks]),bound _ (by simp [Aux.marks])⟩

end MarksFit

theorem relabel_anchored {i : Incidence} {x : ℕ} (hi : i.mark < 2*k-1)
    (h : anchored u stem i x) : anchored v (g stem) i (f x) := by
  have hw := u.relabel_walk size h.1
  rw [u.relabel_mark size i.inner hi] at hw
  exact ⟨hw,by simpa only [twig,changePaths,length_map] using h.2⟩

theorem relabel_forest {x y : ℕ → ℕ} (b : MarksFit k cs xs ys)
    (h : Forest u stem aux cs xs ys x y) :
    Forest v (g stem) (g aux) cs xs ys (f ∘ x) (f ∘ y) := by
  refine ⟨fun i hi => u.relabel_anchored size (b.links (item_mem hi)).1 (h.left i hi),
    fun i hi => u.relabel_anchored size (b.links (item_mem hi)).2 (h.right i hi),?_⟩
  intro z hz
  obtain ⟨hl,hr⟩ := b.stock_mem hz
  have hw := u.relabel_walk size (h.paths z hz).1
  rw [u.relabel_mark size _ hl,u.relabel_mark size _ hr] at hw
  exact ⟨hw,by simpa only [piece,changePaths,length_map] using (h.paths z hz).2⟩

theorem relabel_points (b : MarksFit k cs xs ys) (stem aux : Paths) :
    oldPoints v (g stem) (g aux) cs xs ys = (oldPoints u stem aux cs xs ys).map f := by
  rw [oldPoints,oldPoints,map_append,map_flatMap,map_flatMap]
  apply congrArg₂ (· ++ ·)
  · apply flatMap_congr
    intro c hc
    simp only [stemLabels,twig,changePaths,map_map,map_append,map_cons,map_nil,
      u.relabel_mark size _ (b.links hc).1]
    rfl
  · apply flatMap_congr
    intro z hz
    simp only [points,piece,changePaths,map_map,map_append,map_cons,map_nil,
      u.relabel_mark size _ (b.stock_mem hz).2]
    rfl

theorem relabel_edges (stem aux : Paths) (cs : List Link) (xs ys : List Aux) :
    oldEdges (g stem) (g aux) cs xs ys = (oldEdges stem aux cs xs ys).map e := by
  simp only [oldEdges,map_append,map_flatMap,stemEdges,twig,piece]
  rfl

#print axioms relabel_forest
#print axioms relabel_points
#print axioms relabel_edges

end Cut.Join.Layout
