import Cut.JoinStemAux

/-!
The offset of each mark identifies its path. This defines the two
path tables used by the joining lemma.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} (d : I.Placement W Q)

noncomputable def retrieve (s : Bool) (k : ℕ) (f : Task m → List Edge) :=
  if hy : ∃ y ∈ I.targets Q s, d.key s y = k then f hy.choose else []

theorem retrieve_key {s : Bool} {y : Task m} (hy : y ∈ I.targets Q s)
    (f : Task m → List Edge) : d.retrieve s (d.key s y) f = f y := by
  have hh : ∃ z ∈ I.targets Q s, d.key s z = d.key s y := ⟨y,hy,rfl⟩
  rw [retrieve,dif_pos hh,d.key_inj hh.choose_spec.1 hy hh.choose_spec.2]

noncomputable def keys : Ends := fun j b =>
  d.key (I.side (I.endpoint j b)) (I.endTask j b)

noncomputable def stems : Paths := fun s k =>
  d.retrieve s k (fun y => drawSteps I.u (d.stem s y.2))

noncomputable def auxiliary : Paths := fun s k =>
  d.retrieve s k (fun y => drawSteps I.u (d.auxSteps y.2.1))

noncomputable def paths (i : Fin m) := drawSteps I.u (d.directed i)

noncomputable def record (i : Fin m) : Aux :=
  ⟨d.key true (extra (i,false)),d.key true (extra (i,true)),(d.auxSteps i).length⟩

noncomputable def records := I.extras.map d.record
noncomputable def connections := links L p I.side I.n I.name d.keys d.stems

theorem stems_lookup {j : ℕ} (hj : j < I.n) (b : Bool) :
    d.stems (I.side (I.endpoint j b)) (d.keys j b) = drawSteps I.u (d.twigSteps j b) :=
  d.retrieve_key (end_target hj b) (fun y =>
    drawSteps I.u (d.stem (I.side (I.endpoint j b)) y.2))

theorem aux_lookup {i : Fin m} (hi : i ∈ I.extras) :
    piece d.auxiliary (true,d.record i) = drawSteps I.u (d.auxSteps i) :=
  d.retrieve_key (extra_target hi false) (fun y => drawSteps I.u (d.auxSteps y.2.1))

theorem stems_spec {D : ℕ} (hD : 5 ≤ D) :
    Stems I.u p I.side I.n I.name d.keys d.stems I.primary (D*h) := by
  constructor
  · intro j hj b
    change Walk (I.primary (I.endpoint j b)) (I.u.mark _ _) (d.stems (I.side (I.endpoint j b)) _)
    rw [d.stems_lookup hj b]
    have w := (d.twig_route hj b).walk
    rw [d.finish_label (end_target hj b)] at w
    exact w
  · intro j hj b
    change (d.stems (I.side (I.endpoint j b)) (d.keys j b)).length ≤ _
    rw [d.stems_lookup hj b,drawSteps,length_map]
    exact (d.twig_length hj b).2.trans (Nat.mul_le_mul_right h (by omega))
  · intro j hj b
    change (d.stems (I.side (I.endpoint j b)) (d.keys j b)).filter _ = _
    rw [d.stems_lookup hj b]
    exact (d.twig_route hj b).missed_none

theorem aux_original {z : Stop} (hz : z ∈ stock [] d.records) :
    original I.u d.auxiliary z := by
  obtain ⟨i,hi,rfl⟩ : ∃ i ∈ I.extras, (true,d.record i) = z := by
    simpa [stock,tagged,records,map_map,Function.comp_def] using hz
  rw [original,d.aux_lookup hi,drawSteps,length_map]
  have hw := d.aux_walk hi
  rw [d.finish_label (extra_target hi false),d.finish_label (extra_target hi true)] at hw
  exact ⟨hw,rfl⟩

theorem aux_bound {D : ℕ} (hD : 5 ≤ D) {x : Aux} (hx : x ∈ d.records) :
    0 < x.value ∧ x.value ≤ D*h := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  have hh (b) : d.runLength true (extra (i,b)) = h ∨ d.runLength true (extra (i,b)) = h+1 :=
    (I.target_height (extra_target (Q := Q) hi b) d.v W).2
  have := hh true
  have := hh false
  have := d.parameters.high
  have := d.parameters.enough
  have := Nat.mul_le_mul_right h hD
  simp only [record,auxSteps,length_append,reverseSteps,length_map,length_reverse,
    extension_length,length_cons,length_nil]
  omega

theorem piece_miss {i : Fin m} (hi : i ∈ I.extras) :
    ((drawSteps I.u (d.auxSteps i)).filter (missed I.u.cut)).length = 1 := by
  have eq : missed I.u.cut (leg I.u (I.special i false,I.special i true)) = true := by
    rw [legal_missed (d.special_legal hi)]
    simp [sameColor,special]
  rw [auxSteps,drawSteps,map_append,map_append,filter_append,filter_append,
    show (map (leg I.u) (reverseSteps _)).filter _ = [] from
      (d.extra_route hi false).rev.missed_none,
    show (map (leg I.u) (d.extension _ _ _)).filter _ = [] from
      (d.extra_route hi true).missed_none]
  simp [eq]

#print axioms stems_spec
#print axioms aux_original
#print axioms piece_miss

end Cut.Join.Grid.Initial.Placement
