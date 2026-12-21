import Cut.JoinIndexed

/-!
Deriving the numerical hypotheses of the joining argument from actual
openings. The lengths and the total demand follow by counting the old
edges. Parity follows from the color of each attachment and the crossing
condition on incidence paths.
-/

namespace Cut.Join

open List Exchange G57

variable {m k n₁ n₂ N A B K D C h r : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux}
    {L : ChainLengths m} {p : SkeletonShape m} {stem aux : Paths}
    {tip : Option (Fin m) → ℕ} {short : List (Fin m)} {name : ℕ → Fin m}
    {w : Fin m → List Edge}

def shade (c x : ℕ) := if x ≤ c then 0 else 1

theorem Walk.parity {x y c : ℕ} {es : List Edge} (h : Walk x y es)
    (hc : es.filter (missed c) = []) :
    (shade c x + shade c y) % 2 = es.length % 2 := by
  induction es generalizing x with
  | nil =>
    simp only [Walk,map_nil,nil_append,cons.injEq] at h
    rw [h.1]
    simp only [length_nil]
    omega
  | cons e es ih =>
    simp only [Walk,map_cons,cons_append,cons.injEq] at h
    have hm : missed c e = false := by
      cases he : missed c e
      · rfl
      · simp [he] at hc
    rw [filter_cons_of_neg (by simp [hm])] at hc
    have := ih h.2 hc
    have hp : shade c e.1 + shade c e.2 = 1 := by
      simp only [missed,decide_eq_false_iff_not] at hm
      unfold shade
      split <;> split <;> omega
    rw [h.1,length_cons]
    omega

theorem Layout.shade_mark (u : Layout (2*k-1) N n₁ n₂ A B)
    (side : Bool) {i : ℕ} (hi : i < 2*k-1) :
    shade u.cut (u.mark side i) = side.toNat := by
  have := u.positive
  have := u.left
  cases side <;> simp [shade,mark,outX,inY,cut,width] <;> omega

theorem in_item {α : Type} [Inhabited α] {l : List α} {x : α} (hx : x ∈ l) :
    ∃ i < l.length, item l i = x := by
  obtain ⟨i,hi,hx⟩ := mem_iff_getElem.mp hx
  refine ⟨i,hi,?_⟩
  rw [item,getElem?_eq_getElem hi]
  exact hx

/-- Only geometric conditions and the path length bounds are needed.
Different incidence paths may share an attachment.
Each listed mark itself occurs just once. -/
structure Conditions (u : Layout (2*k-1) N n₁ n₂ A B) (L : ChainLengths m)
    (p : SkeletonShape m) (K D h : ℕ)
    (cs : List Link) (xs ys : List Aux) (tip : Option (Fin m) → ℕ)
    (name : ℕ → Fin m) (stem aux : Paths) : Prop where
  outer : (available cs xs false).Perm (range (2*k-1))
  inner : (available cs ys true).Perm (range (2*k-1))
  colors : ∀ i < cs.length, L.len (name i) % 2 =
    (shade u.cut (tip (some (name i))) + shade u.cut (tip (p (name i)))) % 2
  crossing : ∀ c ∈ cs, (stemEdges stem c).filter (missed u.cut) = []
  outPaths : ∀ x ∈ xs, (piece aux (false,x)).filter (missed u.cut) = []
  long : ∀ c ∈ cs, K*h ≤ c.target
  incidences : ∀ c ∈ cs, c.left.value ≤ D*h ∧ c.right.value ≤ D*h
  paths : ∀ x ∈ xs ++ ys, 0 < x.value ∧ x.value ≤ D*h

namespace Conditions
variable (hc : Conditions u L p K D h cs xs ys tip name stem aux)
include hc

theorem in_range {c : Link} (hm : c ∈ cs) :
    c.left.mark < 2*k-1 ∧ c.right.mark < 2*k-1 := by
  have bound (s : Bool) (x : ℕ) (hx : x ∈ c.marks s) : x < 2*k-1 := by
    have hp : (available cs (if s then ys else xs) s).Perm (range (2*k-1)) := by
      cases s
      · exact hc.outer
      · exact hc.inner
    exact mem_range.mp (hp.subset (mem_append_left _ (mem_flatMap.mpr ⟨c,hm,hx⟩)))
  exact ⟨bound c.left.inner _ (mem_append_left _ (by simp [Incidence.marks])),
    bound c.right.inner _ (mem_append_right _ (by simp [Incidence.marks]))⟩

theorem even_aux {z : Stop} (hz : z ∈ stock xs ys) (ho : original u aux z)
    (he : (piece aux z).filter (missed u.cut) = []) : z.2.value % 2 = 0 := by
  have hp : (available cs (if z.1 then ys else xs) z.1).Perm (range (2*k-1)) := by
    cases z.1
    · exact hc.outer
    · exact hc.inner
  have hm : z.2 ∈ (if z.1 then ys else xs) := by
    rcases mem_append.mp hz with h | h <;> obtain ⟨t,ht,rfl⟩ := mem_map.mp h <;> exact ht
  have bound (x : ℕ) (hx : x ∈ z.2.marks) : x < 2*k-1 :=
    mem_range.mp (hp.subset (mem_append_right _ (mem_flatMap.mpr ⟨_,hm,hx⟩)))
  have ht := ho.1.parity he
  rw [ho.2,u.shade_mark _ (bound _ (by simp [Aux.marks])),
    u.shade_mark _ (bound _ (by simp [Aux.marks]))] at ht
  omega

theorem parity (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux)
    {c : Link} (hm : c ∈ cs) :
    c.target % 2 = (c.base + c.left.inner.toNat + c.right.inner.toNat) % 2 := by
  obtain ⟨i,hi,rfl⟩ := in_item hm
  obtain ⟨hl,hr⟩ := hc.in_range hm
  have he := hc.crossing _ hm
  rw [stemEdges,filter_append,append_eq_nil_iff] at he
  obtain ⟨a,ha⟩ := op.forest.left i hi
  obtain ⟨b,hb⟩ := op.forest.right i hi
  have h₁ := a.parity he.1
  have h₂ := b.parity he.2
  rw [ha,u.shade_mark _ hl] at h₁
  rw [hb,u.shade_mark _ hr] at h₂
  rw [op.target i hi,hc.colors i hi,Link.base]
  omega

end Conditions

#print axioms Conditions.parity

theorem Conditions.exceptions (hc : Conditions u L p K D h cs xs ys tip name stem aux)
    (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux) :
    (ys.filter (fun y => !y.even)).length ≤ r := by
  have bound : (ys.filter (fun y => !y.even)).length ≤
      (((tagged true ys).flatMap (piece aux)).filter (missed u.cut)).length := by
    have hz (y : Aux) (hy : y ∈ ys) : y.even = false →
        0 < ((piece aux (true,y)).filter (missed u.cut)).length := by
      intro he
      by_contra hn
      have hm : (true,y) ∈ stock xs ys := mem_append_right _ (mem_map.mpr ⟨y,hy,rfl⟩)
      have := hc.even_aux hm (op.forest.paths _ hm) (length_eq_zero_iff.mp (by omega))
      change y.value % 2 = 0 at this
      simp [Aux.even,this] at he
    clear op hc
    induction ys with
    | nil => simp [tagged]
    | cons y ys ih =>
      obtain ⟨hy,hz⟩ := forall_mem_cons.mp hz
      specialize ih hz
      rw [filter_cons,tagged,map_cons,flatMap_cons,filter_append,length_append]
      unfold tagged at ih
      cases h : y.even
      · specialize hy h
        simp only [Bool.not_false,if_true,length_cons]
        omega
      · simp only [Bool.not_true,Bool.false_eq_true,if_false]
        omega
  have he := op.exceptions
  rw [oldEdges,stock,flatMap_append,filter_append,filter_append,filter_append,
    length_append,length_append,length_append] at he
  omega

namespace Openings
variable (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux)
include op

theorem old_length :
    (oldEdges stem aux cs xs ys).length = (cs.map Link.base).sum + mass xs + mass ys := by
  have h₁ : (cs.flatMap (stemEdges stem)).length = (cs.map Link.base).sum := by
    rw [length_flatMap]
    apply congrArg List.sum
    apply map_congr_left
    intro c hm
    obtain ⟨i,hi,rfl⟩ := in_item hm
    rw [stemEdges,length_append,(op.forest.left i hi).2,(op.forest.right i hi).2]
    rfl
  have h₂ : ((stock xs ys).flatMap (piece aux)).length = mass xs + mass ys := by
    rw [length_flatMap,map_congr_left
      (show ∀ z ∈ stock xs ys, (piece aux z).length = z.2.value from
        fun z hz => (op.forest.paths z hz).2)]
    rw [stock,map_append,sum_append,tagged,tagged,map_map,map_map]
    rfl
  rw [oldEdges,length_append,h₁,h₂,Nat.add_assoc]

theorem total_length (order : L.order = N+1) :
    (short.flatMap w).length + (cs.map Link.target).sum = N := by
  have ho : (finRange m).toFinset = Finset.univ := by ext i; simp
  have h := (op.split.map L.len).sum_nat
  rw [map_append,sum_append,map_map,← sum_toFinset _ (nodup_finRange m),ho] at h
  have he := indexed_map cs Link.target
  rw [← he,length_flatMap,map_congr_left op.size,
    map_congr_left (show ∀ i ∈ range cs.length, (item cs i).target = (L.len ∘ name) i
      from fun i hi => op.target i (mem_range.mp hi)),h]
  exact Nat.add_right_cancel order

theorem raw_total (order : L.order = N+1) (ho : old₁.Perm (range (n₁-k)))
    (hi : old₂.Perm (range (n₂-k))) :
    (cs.map Link.target).sum = (cs.map Link.base).sum + mass xs + mass ys +
      (N + 1 - n₁ - n₂) + (2*k-1) := by
  have he := op.paid.length_eq
  rw [length_map,length_append,length_append,length_map,length_map,
    ho.length_eq,hi.length_eq,length_range,length_range,op.old_length] at he
  have := op.total_length order
  have := u.positive
  have := u.outer
  have := u.inner
  have := u.left
  have := u.right
  have := u.size
  omega

theorem raw (order : L.order = N+1) (ho : old₁.Perm (range (n₁-k)))
    (hi : old₂.Perm (range (n₂-k))) (hr : 2*r < k)
    (hc : Conditions u L p K D h cs xs ys tip name stem aux) :
    Raw k K D N h n₁ n₂ cs xs ys := by
  refine ⟨hc.outer,hc.inner,?_,by have := hc.exceptions op; omega,hc.long,
    fun _ hm => hc.parity op hm,hc.incidences,hc.paths,op.raw_total order ho hi⟩
  intro x hx
  have hm : (false,x) ∈ stock xs ys := mem_append_left _ (mem_map.mpr ⟨x,hx,rfl⟩)
  exact hc.even_aux hm (op.forest.paths _ hm) (hc.outPaths x hx)

end Openings

#print axioms Openings.raw

theorem Openings.fit (op : Openings u old₁ old₂ L p r cs xs ys tip short name w stem aux)
    (order : L.order = N+1) (hc : Conditions u L p K D h cs xs ys tip name stem aux)
    (hC : 0 < C) (hD : 0 < D) (hk : 2 ≤ k) (hp : 3 ∣ 2*k-1)
    (size : N ≤ D*k*h) (free : k*h ≤ C * (N+1-n₁-n₂)) :
    Fit C D K N h k cs.length n₁ n₂ := by
  have := u.outer
  have := u.inner
  have := u.left
  have := u.right
  refine ⟨hC,hD,hk,hp,by omega,by omega,size,free,?_,?_⟩
  · refine ⟨A+B,?_⟩
    rw [show 2 * (2*k-1) * (A+B) = 2*A*(2*k-1) + 2*B*(2*k-1) by ring]
    have := u.size
    omega
  · have hs : (cs.map (fun _ => K*h)).sum ≤ (cs.map Link.target).sum :=
      sum_le_sum hc.long
    rw [map_const',sum_replicate,smul_eq_mul] at hs
    have := op.total_length order
    omega

/-- Joining the openings, in the coordinates of the original path
lists. The constants C,D use the lower bound 1/C and upper bound D. -/
def Close : Prop :=
  ∀ C D : ℕ, 0 < C → 0 < D → ∃ K₀ k₀ h₀ : ℕ,
    ∀ {m K N h k n₁ n₂ A B r : ℕ}
      {u : Layout (2*k-1) N n₁ n₂ A B} {cs : List Link} {xs ys : List Aux}
      {L : ChainLengths m} {p : SkeletonShape m} {stem aux : Paths}
      {tip : Option (Fin m) → ℕ} {short : List (Fin m)} {name : ℕ → Fin m}
      {w : Fin m → List Edge},
      L.order = N+1 → K₀ ≤ K → k₀ ≤ k → h₀ ≤ h → 3 ∣ 2*k-1 →
      N ≤ D*k*h → k*h ≤ C*(N+1-n₁-n₂) → 2*r < k →
      Openings u (range (n₁-k)) (range (n₂-k)) L p r cs xs ys tip short name w stem aux →
      Conditions u L p K D h cs xs ys tip name stem aux → Indexed L p (N+1) r

theorem close_of_intervals (intervals : IntervalPrinciple) : Close := by
  obtain ⟨F,V,R,_,run⟩ := geometric_joining intervals
  intro C D hC hD
  refine ⟨threshold F C D,3*V+2,128*C*(R+8),?_⟩
  intro m K N h k n₁ n₂ A B r u cs xs ys L p stem aux tip short name w order hK hk hh
    hp size free hr op hc
  exact run (op.fit order hc hC hD (by omega) hp size free) hK (by omega) hh Perm.rfl
    Perm.rfl (op.raw order Perm.rfl Perm.rfl hr hc) op

#print axioms close_of_intervals

end Cut.Join
