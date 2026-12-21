import Cut.JoinStemPaths

/-!
Each consecutive pair of an alternating rank sequence gives a legal
crossing. We also check the passage from a principal vertex to an
anchor, including a direct step when this is the outer root.
-/

namespace Cut.Join.Grid

open List G57

variable {k N n₁ n₂ A B : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {s c : Bool} {r : ℕ → ℕ} {n : ℕ}

theorem alternate_add (c : Bool) (a b : ℕ) :
    alternate (alternate c a) b = alternate c (a+b) := by
  cases c <;> unfold alternate <;> split_ifs <;> first | rfl | omega

theorem alternate_eq {c e : Bool} {a : ℕ} (h : a%2 = (c.toNat + e.toNat)%2) :
    alternate c a = e := by
  cases c <;> cases e <;> simp [alternate] at h ⊢ <;> omega

theorem alternate_next (c : Bool) (n : ℕ) : alternate c n ≠ alternate c (n+1) := by
  cases c <;> unfold alternate <;> split_ifs <;> first | decide | omega

theorem sequence_length (s c : Bool) (r : ℕ → ℕ) (n : ℕ) :
    (sequence s c r n).length = n := by simp [sequence]

theorem sequence_route (h : ∀ t, t ≤ n → (pathVertex s c r t).fits u) :
    Route u (pathVertex s c r 0) (pathVertex s c r n) (sequence s c r n) := by
  induction n with
  | zero => exact ⟨Walk.empty _,by simp [sequence],by simp [sequence]⟩
  | succ n ih =>
    rw [sequence,range_succ,map_append]
    exact (ih (fun t ht => h t (Nat.le_succ_of_le ht))).append
      (Route.one (h n (by omega)) (h _ le_rfl) rfl (alternate_next _ _))

namespace Initial

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

noncomputable def startVertex (W : ℕ) (v : Ranks (Leg m)) (s : Bool) (z : Leg m) : Vertex :=
  ⟨s,I.midColor W s z,I.startRank v s z⟩

theorem boundary_room (s : Bool) : I.boundary s + E*m ≤ I.lastBand s := by
  unfold lastBand topBand
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _

namespace Placement

variable {I} (d : I.Placement W Q)
include d

theorem fits {s : Bool} {x : ℕ} (hx : x < I.lastBand s) (c : Bool) :
    (Vertex.mk s c x).fits I.u := by
  obtain ⟨lo,up,hi,_⟩ := I.old_space d.parameters s
  simp only [Vertex.fits]
  split <;> omega

theorem principal_fits (x : Principal m) : (I.principal x).fits I.u := by
  apply d.fits
  cases hs : I.side x
  · have := I.below_top d.parameters x
    exact this.trans_le ((Nat.le_add_right _ _).trans (I.boundary_room false))
  · exact (I.inner_start (W := W) (Q := Q) hs d.u d.v).2.trans_le
      ((Nat.le_add_right _ _).trans (I.boundary_room true))

theorem shade_primary (x : Principal m) : shade I.u.cut (I.primary x) = (I.color x).toNat :=
  shade_label (d.principal_fits x)

theorem before_bound {z : Leg m} (hz : z ∈ I.anchors Q) {t : ℕ}
    (_ht : t ≤ I.depth W false z.1) : d.beforeRanks z t < I.lastBand false := by
  have b := I.boundary_room false
  change I.top+E*m ≤ I.lastBand false at b
  have early (x) := (I.below_top d.parameters x).trans_le ((Nat.le_add_right _ _).trans b)
  have last := (d.anchors.band _ hz).2.trans_le b
  by_cases hn : z.1 = I.cut
  · rw [beforeRanks,if_pos hn,anchorRanks]
    split
    · exact early _
    · exact last
  obtain ⟨ho,hl⟩ := (I.mem_anchors.mp hz).resolve_left (fun e => hn (congrArg Prod.fst e))
  rw [beforeRanks,if_neg hn,armRanks]
  split
  · exact early _
  split
  · rename_i h
    have mem := (Run.mem_jobs.mp (I.last_job d.parameters ho hl)).1
    have job : (z,t) ∈ Run.jobs (I.firstRuns Q) (I.firstPath W Q) :=
      Run.mem_jobs.mpr ⟨mem,show 1 ≤ t by omega,by simpa [firstPath,Nat.not_le.mpr hl] using h⟩
    exact (d.anchors.early.below _ job).trans_le ((Nat.le_add_right _ _).trans b)
  · exact last

theorem approach_route {s : Bool} {z : Leg m} (hs : I.side (I.port s z) = s)
    (hz : s = false → z ∈ I.anchors Q) :
    Route I.u (I.principal (I.port s z)) (I.startVertex W d.v s z) (d.approach s z) := by
  cases s
  · have eq : d.beforeRanks z 0 = I.rank false (I.port false z) := by
      by_cases hn : z.1 = I.cut <;> simp [beforeRanks,anchorRanks,armRanks,port,hn]
    have last : d.beforeRanks z (I.depth W false z.1) = d.v (z,1) := by
      by_cases hn : z.1 = I.cut <;> simp [beforeRanks,anchorRanks,armRanks,depth,hn]
    have route := sequence_route (s := false) (c := I.color (I.port false z))
      (r := d.beforeRanks z) (n := I.depth W false z.1) (u := I.u)
      (fun _ ht => d.fits (d.before_bound (hz rfl) ht) _)
    simp only [pathVertex,eq,last,show ∀ c, alternate c 0 = c from fun _ => rfl] at route
    unfold principal
    rw [hs]
    exact route
  · have eq : I.principal (I.port true z) = I.startVertex W d.v true z := by
      unfold principal
      rw [hs]
      rfl
    rw [eq]
    exact ⟨Walk.empty _,by simp [approach],by simp [approach]⟩

#print axioms approach_route

end Placement

end Initial

end Cut.Join.Grid
