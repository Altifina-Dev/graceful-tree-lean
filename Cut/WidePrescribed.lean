import Cut.WideForest
import Cut.WideInputs

/-!
The extension to a new order needs one extra check. The outer
payments change with the order, while the inner payments do not.
The rank steps of the placement supply this check separately.
-/

namespace Cut.Join.Layout

open List G57

variable {k M N n₁ n₂ a A : ℕ} (u : Layout (2*k-1) M n₁ n₂ a 0)
    (size : n₁ + 2*A*(2*k-1) + (n₂ + 2*0*(2*k-1)) = N+1)
    {m K D h r C Z : ℕ} {cs : List Link} {xs ys : List Aux} {stem aux : Paths}
    {L : ChainLengths m} {p : SkeletonShape m} {tip : Option (Fin m) → ℕ}
    {short : List (Fin m)} {name : ℕ → Fin m} {w : Fin m → List Edge}
    {o i : Used} {ps qs : List Exchange.Path}

local notation "v" => u.resize size
local notation "f" => u.relabel size
local notation "e" => u.changeEdge size
local notation "g" => u.changePaths size

theorem relabel_labels {s : Bool} (fit : Fills u s (D*h) o ps) :
    (o.labels u s).map f = o.labels v s :=
  u.relabel_used size (fun _ hm => fit.xs.subset (mem_append_right _ hm))
    (fun _ hm => fit.ys.subset (mem_append_right _ hm))

theorem relabel_fills {s : Bool} (fit : Fills u s (D*h) o ps) : Fills v s (D*h) o ps :=
  ⟨fit.xs,fit.ys,fit.paid,fit.marks,fit.bound⟩

theorem relabel_prescribed
    (pre : Prescribed u o i L p K D h r cs xs ys tip short name w stem aux)
    (ho : Fills u false (D*h) o ps) (hi : Fills u true (D*h) i qs)
    (pay : (((short.flatMap w ++ oldEdges stem aux cs xs ys).map e).map gap).Perm
      (o.paid N false ++ i.paid N true)) :
    Prescribed v o i L p K D h r cs xs ys (f ∘ tip) short name (fun j => (w j).map e)
      (g stem) (g aux) := by
  have b : MarksFit k cs xs ys := by
    intro s x hx
    cases s
    · exact ho.relative.subset (mem_append_right _ (pre.outer.subset hx))
    · exact hi.relative.subset (mem_append_right _ (pre.inner.subset hx))
  refine ⟨pre.split,fun j hj => by simpa only [length_map] using pre.size j hj,
    fun j hj => u.relabel_walk size (pre.walk j hj),pre.target,
    u.relabel_forest size b pre.forest,?_,?_,?_,pre.outer,pre.inner,?_,?_,?_,pre.long,
    pre.incidences,pre.paths⟩
  · have eq := pre.labels.map f
    rw [map_cons,map_append,map_append,u.relabel_labels size ho,u.relabel_labels size hi,
      map_map] at eq
    rw [u.relabel_points size b,← map_flatMap,map_map]
    exact eq
  · rw [u.relabel_edges size,← map_flatMap,← map_append]
    exact pay
  · rw [u.relabel_edges size,← map_flatMap,← map_append,u.relabel_filter size,length_map]
    exact pre.exceptions
  · intro j hj
    simpa only [shade,Function.comp_apply,u.relabel_low size] using pre.colors j hj
  · intro c hc
    have eq : stemEdges (g stem) c = (stemEdges stem c).map e := by
      simp only [stemEdges,twig,changePaths,map_append]
    rw [eq,u.relabel_filter size,pre.crossing c hc,map_nil]
  · intro x hx
    change ((piece aux (false,x)).map e).filter _ = []
    rw [u.relabel_filter size,pre.outPaths x hx,map_nil]

theorem wide_of_resize
    (pre : Prescribed u o i L p K D h r cs xs ys tip short name w stem aux)
    (ho : Fills u false (D*h) o ps) (hi : Fills u true (D*h) i qs)
    (pay : (((short.flatMap w ++ oldEdges stem aux cs xs ys).map e).map gap).Perm
      (o.paid N false ++ i.paid N true))
    (hp : 3 ∣ 2*k-1) (bound : N ≤ D*k*h) (free : k*h ≤ C*(N+1-n₁-n₂)) (small : n₁+n₂ ≤ Z) :
    WideAdmits L p C D K N h k r Z :=
  (u.relabel_prescribed size pre ho hi pay).wide_admits (u.relabel_fills size ho)
    (u.relabel_fills size hi) hp bound free small

#print axioms relabel_prescribed
#print axioms wide_of_resize

end Cut.Join.Layout
