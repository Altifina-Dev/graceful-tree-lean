import Cut.Offer

/-! Section 3, with an explicit finite threshold on the number of admissible
scalar choices. All ports used are actual available ports and no port
is needed twice. The return rows can be installed from the released supply. -/
namespace Cut.Rotation

open Fresh List

theorem distinct_rotation {es : List Edge} {K : ℤ} {s : ℕ} {S : Pot}
    {req : Orders} {ok : Admissible}
    (hs : 3 ≤ s) (hk : 10 ≤ K) (ho : Oriented es) (hn : es.Nodup)
    (hc : es.length ≤ 6) (hd : Degree es)
    (h : ∀ e ∈ es, (req e).length = s ∧ (req e).sum = read e S ∧
      (∀ x ∈ req e, Within K x))
    (distinct : ∀ e ∈ es, (req e).Nodup)
    (avail : ∀ e ∈ es, ∀ x ∈ req e, ok e x)
    (rich : Rich s K es ok) :
    ∃ A B : List Pot, ∀ e ∈ es,
      (A.map (read e)).Perm (req e ++ B.map (read e)) ∧
      (A.map (read e)).Nodup ∧ (∀ x ∈ A.map (read e), ok e x ∧ Within (6*K) x) := by
  obtain ⟨X,hX,perm,solve⟩ := rotation (by omega : 0 < s) hk ho hn h
  have nd (e : Edge) (he : e ∈ es) := (perm e he).symm.nodup (distinct e he)
  have ha (e : Edge) (he : e ∈ es) (x : ℤ) (hx : x ∈ X e) :=
    avail e he x ((perm e he).mem_iff.mp hx)
  obtain ⟨v,hv,live,diff⟩ := choose_frame hs hk hX ho hc hd nd rich ha
  have close : perturb s v s = perturb s v 0 := by
    funext a
    simp [perturb]
  let F := frame s S (perturb s v)
  refine ⟨outgoing s F X es,incoming s F X es,?_⟩
  intro e he
  have H := solve (perturb s v) close (fun i a => hv _) e he
  have mem (g : Tag) (hg : g ∈ cells s es e) : g ∈ grid s es ∧ g.1 = e := by
    obtain ⟨hd,hg⟩ := mem_cells.mp hg
    exact ⟨mem_grid.mpr ⟨hd.symm ▸ he,hg⟩,hd⟩
  refine ⟨H.1,?_,?_⟩
  · unfold F
    rw [← read_cells]
    apply (cells_nodup hn s e).map_on
    intro g hg g' hg' h'
    obtain ⟨hu,hw⟩ := mem g hg
    obtain ⟨hu',hw'⟩ := mem g' hg'
    by_contra hne
    exact diff _ hu _ hu' (hw.trans hw'.symm) hne h'
  · intro x hx
    refine ⟨?_,H.2 x hx⟩
    unfold F at hx
    rw [← read_cells] at hx
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hx
    obtain ⟨hu,hw⟩ := mem g hg
    rw [← hw]
    exact live g hu

end Cut.Rotation

#print axioms Cut.Rotation.distinct_rotation
