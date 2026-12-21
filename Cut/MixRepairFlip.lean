import Cut.MixRepairChange

/-!
Reversing one designated signed length w contributes exactly −2w
to its column error. The designated values are kept away from
zero and the fixed endpoint gap.
-/

namespace Cut.MixRepair
open Rotation List

def Short (M w : ℤ) := M ≤ 100*|w| ∧ 100*|w| ≤ 4*M

def delta (e : Edge) (w : ℤ) (d : Edge) := if d = e then w else 0

def flipped (M : ℤ) (e : Edge) (f : Pot) (d : Edge) :=
  if d = e then -signedValue M f d else signedValue M f d

variable {path : Bool} {K M w : ℤ} {owner : Port → Pot} {pool : List Port} {e d : Edge}

theorem gap_bound (h : 10000 ≤ M) : 100*|gap M| < M := by
  unfold gap centerB centerA
  rw [abs_eq_max_neg]
  omega

theorem center_bound (h : 10000 ≤ M) (d : Edge) : 100*|signedCenter M d| ≤ M := by
  unfold signedCenter centerX centerY centerB centerA
  rw [abs_eq_max_neg]
  split <;> try split <;> omega
  omega

theorem Good.of_signed (h : 10000 ≤ M) (he : e ∈ lengths path)
    (nonzero : w ≠ 0) (away : path = true → w ≠ gap M)
    (size : 100*|w| ≤ 48*M) : Good path M (Signed M e w) := by
  have ne : e ≠ anchorEdge := by
    rintro rfl
    cases path <;> contradiction
  refine ⟨mem_length he,?_,fun _ e => (ne e).elim,fun _ => ?_⟩
  · have := center_bound h e
    simp only [Signed,abs_eq_max_neg] at size this ⊢
    omega
  · simpa only [Signed,add_sub_cancel] using And.intro nonzero away

theorem Short.good (a : Short M w) (h : 10000 ≤ M) (he : e ∈ lengths path) :
    Good path M (Signed M e w) := by
  have := gap_bound h
  unfold Short at a
  rw [abs_eq_max_neg] at a this
  exact Good.of_signed h he (by omega) (fun _ => by omega) (by rw [abs_eq_max_neg]; omega)

theorem signed_selected (o : Ordinary path K (Good path M) owner pool)
    (hit : Signed M e w ∈ pool) : signedValue M (owner (Signed M e w)) e = w := by
  have h := (mem_ports.mp (o.own _ hit)).2
  change read e (owner (Signed M e w)) = w-signedCenter M e at h
  rw [signedValue,h,add_sub_cancel]

theorem other_good (o : Ordinary path K (Good path M) owner pool)
    (hit : Signed M e w ∈ pool) (hd : d ∈ edges path) (ne : d ≠ e) :
    Good path M (d,read d (owner (Signed M e w))) := by
  exact ((o _ hit).2 _ (mem_rest.mpr ⟨mem_ports.mpr ⟨hd,rfl⟩,
    fun eq => ne (congrArg Prod.fst eq)⟩)).1

theorem signed_actual (M : ℤ) (f : Pot) (d : Edge) :
    Signed M d (signedValue M f d) = (d,read d f) := by
  simp [Signed,signedValue]

theorem flip_one (h : 10000 ≤ M) (o : Ordinary path K (Good path M) owner pool)
    (he : e ∈ lengths path) (a : Short M w) (hit : Signed M e w ∈ pool) :
    ∃ js, Added path M owner [Signed M e w] js ∧
      ∀ d ∈ lengths path, err path js d = delta e (-2*w) d := by
  let f := owner (Signed M e w)
  have pick : signedValue M f e = w := signed_selected o hit
  have legal : ∀ z ∈ edited path M f (flipped M e f), Good path M z := by
    apply edit_good
    · exact fun _ hd no => other_good o hit hd (fun eq => no (eq.symm ▸ he))
    intro d hd
    by_cases eq : d = e
    · subst d
      have neg : Short M (-w) := by simpa [Short] using a
      rw [flipped,if_pos rfl,pick]
      exact neg.good h he
    · rw [flipped,if_neg eq,signed_actual]
      exact other_good o hit (mem_length hd) eq
  have keep : ((edited path M f (flipped M e f)).map (actual path M)).Perm
      ((ports path f).map (actual path M)) := by
    apply edit_assets
    apply Perm.of_eq
    apply map_congr_left
    intro d _
    unfold flipped
    split <;> simp
  refine ⟨_,⟨edit_counts path M f (flipped M e f),?_,legal,?_⟩,?_⟩
  · rw [edited,length_map]
    exact edges_le _
  · rw [map_cons,map_nil,contents,flatMap_cons,flatMap_nil,append_nil]
    exact keep
  · intro d hd
    rw [edit_error _ _ _ hd,flipped,delta]
    split
    · subst d
      rw [pick]
      omega
    · omega

#print axioms flip_one

end Cut.MixRepair
