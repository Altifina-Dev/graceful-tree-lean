import Cut.LayerMarks

/-!
Reservations and disjoint mergers in Section 6. The candidate sets
already exclude holes. We remove collisions with previously placed
rows, counting both payments of a merger.
-/

namespace Cut.Opening
open List Exchange

private theorem avoid {F : Finset ℕ} (used paid : List ℕ) (a b : ℕ)
    (room : used.length + 2*paid.length < F.card) :
    ∃ z ∈ F, z ∉ used ∧ a+z ∉ paid ∧ b+z ∉ paid := by
  let shift (x : ℕ) := paid.toFinset.image (fun i => i-x)
  have size (x : ℕ) : (shift x).card ≤ paid.length :=
    Finset.card_image_le.trans (toFinset_card_le _)
  have h := Finset.card_union_le used.toFinset (shift a ∪ shift b)
  have k := Finset.card_union_le (shift a) (shift b)
  have he : (used.toFinset ∪ (shift a ∪ shift b)).card < F.card := by
    have := toFinset_card_le used
    have := size a
    have := size b
    omega
  obtain ⟨z,hz,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  simp only [Finset.mem_union, mem_toFinset, not_or] at hout
  exact ⟨z,hz,hout.1,fun ha => hout.2.1 (Finset.mem_image.mpr
    ⟨a+z,mem_toFinset.mpr ha,by omega⟩), fun hb => hout.2.2 (Finset.mem_image.mpr
    ⟨b+z,mem_toFinset.mpr hb,by omega⟩)⟩

private theorem select_rows (src : List ℕ) (cost : ℕ → ℕ) (choices : ℕ → Finset ℕ)
    (hd : src.Nodup) (room : ∀ i ∈ src, 3*src.length ≤ (choices i).card) :
    ∃ f, (src.map f).Nodup ∧ (src.map (fun x => cost x+f x)).Nodup ∧
      ∀ i ∈ src, f i ∈ choices i := by
  induction src with
  | nil => exact ⟨id, by simp⟩
  | cons i src ih =>
    obtain ⟨hne,hd⟩ := nodup_cons.mp hd
    obtain ⟨f,hf,hp,hc⟩ := ih hd (fun j hj => by
      have := room _ (mem_cons_of_mem _ hj)
      rw [length_cons] at this
      omega)
    have h := room _ (mem_cons_self ..)
    rw [length_cons] at h
    obtain ⟨z,hz,hu,hp',_⟩ := avoid (F := choices i) (src.map f)
      (src.map (fun x => cost x+f x)) (cost i) (cost i) (by simp only [length_map]; omega)
    let g := fun j => if j = i then z else f j
    have gi : g i = z := if_pos rfl
    have gj (j : ℕ) (hj : j ∈ src) : g j = f j := if_neg (fun eq : j = i => hne (eq ▸ hj))
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [map_cons,gi,map_congr_left gj]
      exact nodup_cons.mpr ⟨hu,hf⟩
    · have eq : src.map (fun x => cost x+g x) = src.map (fun x => cost x+f x) :=
        map_congr_left (fun j hj => by rw [gj j hj])
      rw [map_cons,gi,eq]
      exact nodup_cons.mpr ⟨hp',hp⟩
    · intro j hj
      rcases mem_cons.mp hj with rfl | hj
      · exact gi.symm ▸ hz
      · rw [gj _ hj]
        exact hc _ hj

def menu (cand allowed : Finset ℕ) (x : ℕ) := cand.filter (fun y => x+y ∈ allowed)

/-- The four new lists are all simple. The first and second payments
lie in disjoint sets, as in the two reservation windows of the paper. -/
structure Reserved (src : List ℕ) (Y X low high : Finset ℕ) (f g : ℕ → ℕ) : Prop where
  via : (src.map f).Nodup
  finish : (src.map g).Nodup
  sums : (src.map (fun x => x+f x) ++ src.map (fun x => g x+f x)).Nodup
  allowed : ∀ i ∈ src, f i ∈ Y ∧ g i ∈ X ∧ i+f i ∈ low ∧ g i+f i ∈ high

theorem reserve_rows {src : List ℕ} {Y X low high : Finset ℕ}
    (hd : src.Nodup) (hs : Disjoint low high)
    (first : ∀ i ∈ src, 3*src.length ≤ (menu Y low i).card)
    (second : ∀ i ∈ Y, 3*src.length ≤ (menu X high i).card) :
    ∃ f g, Reserved src Y X low high f g := by
  obtain ⟨f,hf,hp,hc⟩ := select_rows src id (menu Y low) hd first
  have sel₁ (i : ℕ) (hi : i ∈ src) := Finset.mem_filter.mp (hc i hi)
  obtain ⟨g,hg,hq,hw⟩ := select_rows src f (fun i => menu X high (f i)) hd
    (fun i hi => second _ (sel₁ i hi).1)
  have sel₂ (i : ℕ) (hi : i ∈ src) := Finset.mem_filter.mp (hw i hi)
  have both (i : ℕ) (hi : i ∈ src) : f i ∈ Y ∧ g i ∈ X ∧ i+f i ∈ low ∧ g i+f i ∈ high :=
    ⟨(sel₁ i hi).1,(sel₂ i hi).1,(sel₁ i hi).2,by rw [Nat.add_comm]; exact (sel₂ i hi).2⟩
  have eq : src.map (fun x => g x + f x) = src.map (fun x => f x + g x) :=
    map_congr_left (fun _ _ => Nat.add_comm _ _)
  refine ⟨f,g,hf,hg,hp.append (eq.symm ▸ hq) ?_,both⟩
  intro z hz hz'
  obtain ⟨i,hi,he⟩ := mem_map.mp hz
  obtain ⟨j,hj,he'⟩ := mem_map.mp hz'
  exact Finset.disjoint_left.mp hs (he ▸ (both i hi).2.2.1) (he' ▸ (both j hj).2.2.2)

/-- Insert the selected reservations at the end of the construction. -/
theorem Reserved.restore {src : List ℕ} {Y X low high : Finset ℕ} {f g : ℕ → ℕ}
    (r : Reserved src Y X low high f g) {ps : List Path} {xs ys sums : List ℕ}
    (h : Covers ps xs ys sums src) :
    Covers (ps.map (grow [] f g)) (xs ++ src.map g) (ys ++ src.map f)
      (sums ++ (src.map (fun x => x+f x) ++ src.map (fun x => g x+f x))) (src.map g) ∧
    (src.map (fun x => x+f x) ++ src.map (fun x => g x+f x)).Nodup ∧
    ∀ p ∈ ps, (grow [] f g p).edges.length = p.edges.length + 4 := by
  have out := Opening.restore (f := f) (g := g) h (Perm.refl _) (Perm.refl _)
    (Perm.refl _) (Perm.refl _)
  exact ⟨out.1,r.sums,out.2⟩

def mergeMenu (Y sums : Finset ℕ) (p q : Path) :=
  Y.filter (fun y => p.last+y ∈ sums ∧ q.first+y ∈ sums)

/-- Any prescribed disjoint oriented pairs with enough candidate Y
positions can be merged simultaneously with all payments distinct. -/
theorem merge_rows {pairs : List (Path × Path)} {Y sums : Finset ℕ}
    (distinct : ∀ a ∈ pairs, a.1.last ≠ a.2.first)
    (room : ∀ a ∈ pairs, 5*pairs.length ≤ (mergeMenu Y sums a.1 a.2).card) :
    ∃ ms : List Pairing, ms.map (fun a => (a.1,a.2.2)) = pairs ∧
      (ms.map (fun a => a.2.1)).Nodup ∧ (ms.flatMap Pairing.spent).Nodup ∧
      ∀ a ∈ ms, a.2.1 ∈ mergeMenu Y sums a.1 a.2.2 := by
  induction pairs with
  | nil => exact ⟨[],by simp⟩
  | cons a pairs ih =>
    obtain ⟨ms,hm,hu,hp,hf⟩ := ih (fun i hi => distinct i (mem_cons_of_mem _ hi))
      (fun i hi => by
        have := room i (mem_cons_of_mem _ hi)
        rw [length_cons] at this
        omega)
    have hs : (ms.flatMap Pairing.spent).length = 2*ms.length := by
      clear hm hu hp hf
      induction ms with
      | nil => rfl
      | cons j ms hj =>
        rw [flatMap_cons, length_append, hj, length_cons]
        have e : (Pairing.spent j).length = 2 := rfl
        omega
    have hl := congrArg List.length hm
    rw [length_map] at hl
    have size := room _ (mem_cons_self ..)
    rw [length_cons] at size
    obtain ⟨y,hy,hn,h₁,h₂⟩ := avoid (F := mergeMenu Y sums a.1 a.2)
      (ms.map (fun a => a.2.1)) (ms.flatMap Pairing.spent) a.1.last a.2.first
      (by rw [length_map,hs]; omega)
    refine ⟨(a.1,y,a.2) :: ms, ?_, ?_, ?_, ?_⟩
    · rw [map_cons,hm]
    · exact nodup_cons.mpr ⟨hn,hu⟩
    · have ne := distinct _ (mem_cons_self ..)
      have ne' : a.1.last+y ≠ a.2.first+y := by omega
      exact nodup_cons.mpr ⟨fun h => (not_or.mpr ⟨ne',h₁⟩) (mem_cons.mp h),
        nodup_cons.mpr ⟨h₂,hp⟩⟩
    · intro i hi
      rcases mem_cons.mp hi with rfl | hi
      · exact hy
      · exact hf i hi

/-- Deleting a hole in the payment list excludes at most one candidate
for each end of a proposed extension. -/
theorem menu_size {Y S : Finset ℕ} {u : ℕ} (I J : Finset ℕ)
    (h : ∀ i ∈ I, u+i ∈ J) :
    I.card ≤ (menu Y S u).card + (I \ Y).card + (J \ S).card := by
  let banned := (J \ S).image (fun j => j-u)
  have he : I ⊆ menu Y S u ∪ (I \ Y) ∪ banned := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hY : i ∈ Y
    · by_cases hS : u+i ∈ S
      · exact .inl (.inl (Finset.mem_filter.mpr ⟨hY,hS⟩))
      · exact .inr (Finset.mem_image.mpr
          ⟨u+i, Finset.mem_sdiff.mpr ⟨h i hi,hS⟩,by omega⟩)
    · exact .inl (.inr (Finset.mem_sdiff.mpr ⟨hi,hY⟩))
  exact (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le))

theorem mergeMenu_size {Y S : Finset ℕ} {p q : Path} (I J : Finset ℕ)
    (h : ∀ i ∈ I, p.last+i ∈ J ∧ q.first+i ∈ J) :
    I.card ≤ (mergeMenu Y S p q).card + (I \ Y).card + 2*(J \ S).card := by
  let banned := (J \ S).image (fun j => j-q.first)
  have sub : menu (I ∩ Y) S p.last ⊆ mergeMenu Y S p q ∪ banned := by
    intro i hi
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi',hy⟩ := Finset.mem_inter.mp hI
    rw [Finset.mem_union]
    by_cases hS : q.first+i ∈ S
    · exact .inl (Finset.mem_filter.mpr ⟨hy,hp,hS⟩)
    · exact .inr (Finset.mem_image.mpr
        ⟨q.first+i, Finset.mem_sdiff.mpr ⟨(h i hi').2,hS⟩,by omega⟩)
  have b := menu_size (Y := I ∩ Y) (S := S) I J (fun i hi => (h i hi).1)
  have e : I \ (I ∩ Y) = I \ Y := by ext i; simp
  rw [e] at b
  have h₁ := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h₂ : banned.card ≤ (J \ S).card := Finset.card_image_le
  omega

/-- On the merger band in units of one tenth of the width, the allowed
Y positions run from t+10r through t+12r. -/
theorem merge_band {Y S : Finset ℕ} {pairs : List (Path × Path)} {t r : ℕ}
    (ends : ∀ a ∈ pairs, t+3*r ≤ a.1.last ∧ a.1.last ≤ t+5*r ∧
      t+3*r ≤ a.2.first ∧ a.2.first ≤ t+5*r)
    (distinct : ∀ a ∈ pairs, a.1.last ≠ a.2.first)
    (room : 5*pairs.length + (Finset.Icc (t+10*r) (t+12*r) \ Y).card +
      2*(Finset.Icc (2*t+13*r) (2*t+17*r) \ S).card ≤ 2*r+1) :
    ∃ ms : List Pairing, ms.map (fun a => (a.1,a.2.2)) = pairs ∧
      (ms.map (fun a => a.2.1)).Nodup ∧ (ms.flatMap Pairing.spent).Nodup ∧
      ∀ a ∈ ms, a.2.1 ∈ mergeMenu Y S a.1 a.2.2 := by
  apply merge_rows distinct
  intro a ha
  have lim := ends a ha
  have k := mergeMenu_size (p := a.1) (q := a.2) (Y := Y) (S := S)
    (Finset.Icc (t+10*r) (t+12*r)) (Finset.Icc (2*t+13*r) (2*t+17*r))
    (by intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega)
  rw [Nat.card_Icc] at k
  omega

/-- The separated reservation windows. Each source rank is at most r,
and the final half-width is measured in units of ten times r. -/
theorem reserve_bands {src : List ℕ} {Y X low high : Finset ℕ} {F r : ℕ}
    (hd : src.Nodup) (hs : Disjoint low high)
    (hF : 8*r ≤ F) (hu : ∀ i ∈ src, i ≤ r)
    (hy : ∀ i ∈ Y, F-8*r ≤ i ∧ i ≤ F-7*r)
    (room₁ : 3*src.length + (Finset.Icc (F-8*r) (F-7*r) \ Y).card +
      (Finset.Icc (F-8*r) (F-6*r) \ low).card ≤ r+1)
    (room₂ : 3*src.length + (Finset.Icc (F-6*r) (F-5*r) \ X).card +
      (Finset.Icc (2*F-14*r) (2*F-12*r) \ high).card ≤ r+1) :
    ∃ f g, Reserved src Y X low high f g := by
  apply reserve_rows hd hs
  · intro i hi
    have := hu i hi
    have k := menu_size (u := i) (Y := Y) (S := low)
      (Finset.Icc (F-8*r) (F-7*r)) (Finset.Icc (F-8*r) (F-6*r))
      (by intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega)
    rw [Nat.card_Icc] at k
    omega
  · intro i hi
    have := hy i hi
    have k := menu_size (u := i) (Y := X) (S := high)
      (Finset.Icc (F-6*r) (F-5*r)) (Finset.Icc (2*F-14*r) (2*F-12*r))
      (by intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega)
    rw [Nat.card_Icc] at k
    omega

#print axioms reserve_bands
#print axioms merge_band
#print axioms reserve_rows
#print axioms Reserved.restore
#print axioms merge_rows

end Cut.Opening
