import Cut.MixRepairTests

/-!
Insert one free potential at a time. Every edge to a previously
inserted point gives a test of the form c+t or c−t. To prescribe
a displacement x, choose its two endpoint values near x/2 and −x/2.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh Rotation.Point List

variable {path : Bool} {K : ℤ} {n : ℕ} {ok : Admissible} {used : Orders}

def Ready (K : ℤ) (ok : Admissible) (used : Orders) (e : Edge) (x : ℤ) :=
  Within K x ∧ ok e x ∧ x ∉ used e

private def query (f : Pot) (a : Point) (e : Edge) : Test :=
  (e,if e.1 = a then (-f e.2,1) else (f e.1,-1))

private theorem query_read {f : Pot} {a : Point} {e : Edge} {v : ℤ}
    (m : e ∈ incident (edges path) a) :
    read e (Function.update f a v) = (query f a e).2.1+(query f a e).2.2*v := by
  obtain ⟨hit,h⟩ := Finset.mem_filter.mp m
  have ne := different (mem_toFinset.mp hit)
  rcases h with rfl|rfl
  · simp [Rotation.read,col,query,ne.symm]
    omega
  · simp [Rotation.read,col,query,ne]
    omega

private theorem next (hk : 10 ≤ K) (h : Rich n K (edges path) ok)
    (cap : ∀ e ∈ edges path, (used e).length ≤ n)
    (f : Pot) (small : ∀ a, Within (K/2+1) (f a)) (a : Point) :
    ∃ v, Within (K/2+1) v ∧ ∀ e ∈ incident (edges path) a,
      Ready K ok used e (read e (Function.update f a v)) := by
  let C := (incident (edges path) a).image (query f a)
  have size : C.card ≤ 24 := Finset.card_image_le.trans ((edges_deg path a).trans (by decide))
  have tight (e : Edge) (v : ℤ) (hv : Within (K/10) v) :
      Within K ((query f a e).2.1 + (query f a e).2.2*v) := by
    have := small e.1
    have := small e.2
    unfold Within at *
    unfold query
    split <;> simp only [one_mul,neg_mul] <;> omega
  have tests (b : Test) (hb : b ∈ C) : b.1 ∈ edges path ∧
      (b.2.2 = 1 ∨ b.2.2 = -1) ∧ ∀ t, Within (K/10) t → Within (6*K) (b.2.1+b.2.2*t) := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨mem_toFinset.mp (Finset.mem_filter.mp he).1,?_,?_⟩
    · unfold query
      split <;> simp
    · intro v hv
      have := tight e v hv
      unfold Within at *
      omega
  obtain ⟨v,hv,live⟩ := scalar_choice h cap C size tests
  refine ⟨v,by unfold Within at *; omega,?_⟩
  intro e he
  rw [query_read he]
  exact ⟨tight e v hv,live _ (Finset.mem_image_of_mem _ he)⟩

private def SetUp (path : Bool) (K : ℤ) (ok : Admissible) (used : Orders)
    (skip : Edge → Prop) (xs : List Point) (f : Pot) :=
  (∀ a, Within (K/2+1) (f a)) ∧ ∀ e ∈ edges path, ¬skip e →
    e.1 ∈ xs → e.2 ∈ xs → Ready K ok used e (read e f)

private theorem extend (hk : 10 ≤ K) (h : Rich n K (edges path) ok)
    (cap : ∀ e ∈ edges path, (used e).length ≤ n)
    {skip : Edge → Prop} (more : List Point) {xs : List Point} {f : Pot}
    (start : SetUp path K ok used skip xs f) :
    ∃ g, (∀ a ∈ xs, g a = f a) ∧ SetUp path K ok used skip (more ++ xs) g := by
  induction more with
  | nil => exact ⟨f,fun _ _ => rfl,start⟩
  | cons a more ih =>
    obtain ⟨g,fixed,good⟩ := ih
    rw [cons_append]
    by_cases hit : a ∈ more ++ xs
    · have sub : a :: (more ++ xs) ⊆ more ++ xs := cons_subset.mpr ⟨hit,Subset.refl _⟩
      exact ⟨g,fixed,good.1,fun e he no m l => good.2 e he no (sub m) (sub l)⟩
    obtain ⟨v,sv,ready⟩ := next hk h cap g good.1 a
    refine ⟨Function.update g a v,?_,?_,?_⟩
    · intro z hz
      have ne : z ≠ a := fun e => hit (mem_append_right _ (e ▸ hz))
      rw [Function.update_of_ne ne]
      exact fixed _ hz
    · intro z
      by_cases ne : z = a
      · subst z
        simpa using sv
      · rw [Function.update_of_ne ne]
        exact good.1 _
    · intro e he no m l
      by_cases touch : a = e.1 ∨ a = e.2
      · exact ready e (Finset.mem_filter.mpr ⟨mem_toFinset.mpr he,touch⟩)
      have left : e.1 ≠ a := fun b => touch (.inl b.symm)
      have right : e.2 ≠ a := fun b => touch (.inr b.symm)
      have eq : read e (Function.update g a v) = read e g := by
        simp [Rotation.read,col,left,right]
      rw [eq]
      exact good.2 e he no ((mem_cons.mp m).resolve_left left) ((mem_cons.mp l).resolve_left right)

private theorem all_points (a : Point) (xs : List Point) : a ∈ [p,q,r,t] ++ xs := by
  cases a <;> simp

theorem companion (hk : 10 ≤ K) (h : Rich n K (edges path) ok)
    (cap : ∀ e ∈ edges path, (used e).length ≤ n)
    {e : Edge} (he : e ∈ edges path) {x : ℤ} (hx : Within K x) :
    ∃ f : Pot, read e f = x ∧ ∀ d ∈ edges path, d ≠ e → Ready K ok used d (read d f) := by
  let g : Pot := fun a => if a = e.1 then x-x/2 else -(x/2)
  have ne := different he
  have start : SetUp path K ok used (· = e) [e.1,e.2] g := by
    refine ⟨fun a => ?_,?_⟩
    · unfold Within at *
      unfold g
      split <;> omega
    · intro d hd de left right
      have diff := different hd
      have rev : d ≠ e.swap := by
        rintro rfl
        exact oriented path _ _ he hd
      simp only [mem_cons,not_mem_nil,or_false] at left right
      rcases left with l|l <;> rcases right with r|r
      · exact (diff (l.trans r.symm)).elim
      · exact (de (Prod.ext l r)).elim
      · exact (rev (Prod.ext l r)).elim
      · exact (diff (l.trans r.symm)).elim
  obtain ⟨f,agree,live⟩ := extend hk h cap [p,q,r,t] start
  refine ⟨f,?_,fun d hd no => live.2 d hd no (all_points ..) (all_points ..)⟩
  rw [Rotation.read,col,agree e.1 (by simp),agree e.2 (by simp)]
  simp [g,ne.symm]

theorem padding (hk : 10 ≤ K) (h : Rich n K (edges path) ok)
    (cap : ∀ e ∈ edges path, (used e).length ≤ n) :
    ∃ f : Pot, ∀ d ∈ edges path, Ready K ok used d (read d f) := by
  have start : SetUp path K ok used (fun _ => False) [] (fun _ => 0) :=
    ⟨fun _ => by change Within _ 0; unfold Within; omega,by simp⟩
  obtain ⟨f,_,live⟩ := extend hk h cap [p,q,r,t] start
  exact ⟨f,fun d hd => live.2 d hd id (all_points ..) (all_points ..)⟩

#print axioms companion
#print axioms padding

end Cut.MixRepair
