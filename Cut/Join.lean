import Cut.Transfers

/-!
The meeting of the two openings in Sections 5 and 8.

Local X is the marked side in each opening. The inner indices run in the
opposite direction to the outer indices. In particular a join at offset j
of the inner forest must go to its final mark p - 1 - j in local order.
We use deficits on the outside and differences minus one on the inside.
-/

namespace Cut.Join

open List Exchange Packets Transfers

def reverseIndex (n i : ℕ) := n - 1 - i

theorem reverse_perm (n : ℕ) :
    ((range n).map (reverseIndex n)).Perm (range n) := by
  apply Subperm.perm_of_length_le _ (by simp)
  apply subperm_of_subset
  · apply Nodup.map_on _ nodup_range
    simp only [mem_range, reverseIndex]
    intro i hi j hj
    omega
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    rw [mem_range] at hi ⊢
    unfold reverseIndex
    omega

private theorem flip_deficits {N m : ℕ} (hm : m ≤ N) :
    ((range m).map (reverseIndex N)).Perm (interval (N - m) m) := by
  refine Perm.trans (Perm.of_eq ?_) ((reverse_perm m).map (N - m + ·))
  rw [map_map]
  apply map_congr_left
  intro i hi
  rw [mem_range] at hi
  simp only [Function.comp_def, reverseIndex]
  omega

/-- Apply the local origin shift to the sums in an extension. -/
def fees (n p : ℕ) (ps : List Path) :=
  (ps.flatMap Path.sums).map (n - p + ·)

/-- The forest now has n + 2dp vertices and still k components. -/
theorem grow {p k n d : ℕ} {ps : List Path} {old : List ℕ}
    (hk : 0 < k) (hp : p = 2 * k - 1) (hn : p ≤ n)
    (h : Cover p (k - 1) d ps) (ho : old.Perm (range (n - k))) :
    (old ++ fees n p ps).Perm (range (n + 2 * d * p - k)) := by
  rw [show n + 2 * d * p - k = n - k + 2 * d * p by omega, range_add]
  refine ho.append ((h.sums.map _).trans (Perm.of_eq ?_))
  rw [map_map]
  apply map_congr_left
  intro i _
  simp only [Function.comp_def]
  omega

/-- Gaps paid by the p joins, measured as deficits from N. -/
def joins (n p : ℕ) (γ : ℕ → ℕ) :=
  (range p).map (fun i => n - p + i + γ i)

theorem join_perm {n p k : ℕ} (hk : 0 < k) (hp : p = 2 * k - 1) (hn : p ≤ n) :
    (joins n p (shift (k-1))).Perm (interval (n - k) p) := by
  have hc := cyclic_sums (k - 1)
  rw [show width (k - 1) = p by unfold width; omega] at hc
  have h := hc.map (n - p + ·)
  rw [interval, map_map, map_map] at h
  refine Perm.trans (Perm.of_eq (map_congr_left ?_)) (h.trans (Perm.of_eq (map_congr_left ?_)))
  · intro i _
    exact Nat.add_assoc _ _ _
  · intro i _
    simp only [Function.comp_def]
    omega

/-- The three lists partition the entire range of deficits. -/
theorem partition {N p k n₁ n₂ : ℕ} {outer inner : List ℕ}
    (hk : 0 < k) (hp : p = 2 * k - 1) (h₁ : p ≤ n₁) (h₂ : p ≤ n₂)
    (size : n₁ + n₂ = N + 1)
    (ho : outer.Perm (range (n₁ - k))) (hi : inner.Perm (range (n₂ - k))) :
    (outer ++ joins n₁ p (shift (k-1)) ++ inner.map (reverseIndex N)).Perm (range N) := by
  have h := (hi.map (reverseIndex N)).trans (flip_deficits (by omega))
  have g : (outer ++ joins n₁ p (shift (k-1))).Perm (range (n₁-k+p)) := by
    rw [range_add]
    exact ho.append (join_perm hk hp h₁)
  have he : N - (n₂ - k) = n₁ - k + p := by omega
  rw [he] at h
  refine (g.append h).trans (Perm.of_eq ?_)
  rw [interval, ← range_add, show (n₁ - k + p) + (n₂ - k) = N by omega]

/-- Every new position is available exactly once, in the coordinates
of the growing opening. The original marks are excluded. -/
theorem new_positions {p k d : ℕ} {ps : List Path}
    (cover : Cover p (k - 1) d ps) (a b : ℕ) :
    ((ps.flatMap Path.after).map (a + ·)).Perm (interval (a+p) (d*p)) ∧
    ((ps.flatMap Path.ys).map (b + ·)).Perm (interval b (d*p)) := by
  refine ⟨(cover.new_xs.map _).trans (Perm.of_eq ?_), cover.ys.map _⟩
  rw [interval, map_map, interval]
  exact map_congr_left (fun _ _ => (Nat.add_assoc _ _ _).symm)

/-- In an outer opening a crossing edge joins the two global labels
x and N-y. Its difference is N-(x+y). In a reversed inner opening
the two labels are w-1-x and w+y, where w is the final X size. -/
theorem crossing_labels {N w x y : ℕ} (hx : x < w) (hy : w + y ≤ N) :
    x < w ∧ w ≤ N - y ∧
    (((x : ℤ) - (↑(N-y) : ℤ)).natAbs = N - (x+y)) ∧
    w-1-x < w ∧ w ≤ w+y ∧
    (((↑(w-1-x) : ℤ) - ↑(w+y)).natAbs = x+y+1) := by
  omega

/-- If the grown outer lists have lengths a,b, the join connects X at
a-p+i and the inner Y mark whose local index among the p marks is
p-1-j, having global Y coordinate b+j. -/
theorem join_labels {N p a b i j : ℕ} (ha : p ≤ a) (hi : i < p) (hj : j < p)
    (hsize : a + b + p ≤ N + 1) :
    a-p+i < a ∧ a ≤ N-(b+j) ∧
    (((↑(a-p+i) : ℤ) - ↑(N-(b+j))).natAbs = N - (a+b-p+i+j)) ∧
    p - 1 - reverseIndex p j = j := by
  unfold reverseIndex
  omega

#print axioms partition
#print axioms join_labels

/-- All coordinates of the two systems of extension paths, the prescribed
pairing of their starting marks, and the global deficit inventory. -/
structure Joined (p k N n₁ n₂ A B : ℕ) (old₁ old₂ : List ℕ)
    (mate : ℕ → ℕ) (ps qs : List Path) (len : ℕ → ℕ) : Prop where
  outer : Acts p (k-1) A ps mate len
  inner : Acts p (k-1) B qs (reverseIndex p ∘ shift (k-1)) (fun _ => 2 * B)
  pairing : ∀ u, u < p → ∃ q ∈ ps, ∃ w ∈ qs,
    q.first = u ∧ w.first = mate u ∧
    q.last = A * p + mate u ∧ w.last = B * p + reverseIndex p (shift (k-1) (mate u)) ∧
    q.edges.length + w.edges.length + 1 = len u + 2 * B + 1
  deficits : ((old₁ ++ fees n₁ p ps) ++ joins (n₁ + 2 * A * p) p (shift (k-1)) ++
    (old₂ ++ fees n₂ p qs).map (reverseIndex N)).Perm (range N)

theorem joined_of_acts {p k N n₁ n₂ A B : ℕ} {old₁ old₂ : List ℕ}
    {mate len : ℕ → ℕ} {ps qs : List Path} (hk : 0 < k) (hp : p = 2 * k - 1)
    (h₁ : p ≤ n₁) (h₂ : p ≤ n₂)
    (size : (n₁ + 2 * A * p) + (n₂ + 2 * B * p) = N + 1)
    (ho : old₁.Perm (range (n₁ - k))) (hi : old₂.Perm (range (n₂ - k)))
    (outer : Acts p (k-1) A ps mate len)
    (inner : Acts p (k-1) B qs (reverseIndex p ∘ shift (k-1)) (fun _ => 2 * B)) :
    Joined p k N n₁ n₂ A B old₁ old₂ mate ps qs len := by
  refine ⟨outer, inner, ?_, ?_⟩
  · intro u hu
    have hm := outer.perm.subset (mem_map.mpr ⟨u, mem_range.mpr hu, rfl⟩)
    obtain ⟨q,hq,eq⟩ := mem_map.mp (outer.starts.symm.subset (mem_range.mpr hu))
    obtain ⟨w,hw,ew⟩ := mem_map.mp (inner.starts.symm.subset hm)
    obtain ⟨hqa,hqb⟩ := outer.action _ hq
    obtain ⟨hwa,hwb⟩ := inner.action _ hw
    rw [eq] at hqa hqb
    rw [ew] at hwa
    exact ⟨q,hq,w,hw,eq,ew,hqa,hwa,by rw [hqb,hwb]⟩
  · exact partition hk hp (by omega) (by omega) size
      (grow hk hp h₁ outer.toCover ho) (grow hk hp h₂ inner.toCover hi)

private theorem inner_perm {p k : ℕ} (hk : 0 < k) (hp : p = 2 * k - 1) :
    ((range p).map (reverseIndex p ∘ shift (k-1))).Perm (range p) := by
  have h := shift_perm (k-1)
  rw [show width (k-1) = p by unfold width; omega] at h
  rw [← map_map]
  exact (h.map _).trans (reverse_perm p)

/-- After the auxiliary paths have been paired into packets, the packet
assignment precedes the choice of meetings. The values a and b are in
pairs of edges. H bounds a packet, M counts reserved ends per boundary,
R counts transfer rounds, and D and B count final permutation passes. -/
def Assembly : Prop :=
  ∃ K V L : ℕ, 0 < K ∧ ∀ v, V ≤ v → v % 2 = 1 →
    ∀ {k N n₁ n₂ s t H M R D B : ℕ} {a b y : ℕ → ℕ} {old₁ old₂ : List ℕ},
      3 * v = 2 * k - 1 → 3 * v ≤ n₁ → 3 * v ≤ n₂ →
      (n₁ + 2 * (4 * R + D) * (3 * v)) + (n₂ + 2 * B * (3 * v)) = N + 1 →
      old₁.Perm (range (n₁ - k)) → old₂.Perm (range (n₂ - k)) →
      0 < H → 0 < M → K * (s * M) ≤ 3 * v → H ≤ R * M → L ≤ D → L ≤ B →
      (∀ i < s, H * (M+1) ≤ a i) → (∀ i < t, 0 < b i) → (∀ i < t, b i ≤ H) →
      total a s = total b t → Inside 0 (3 * v) ((range (2 * t)).map y) →
      ∃ j d, Plan a b s t H M j d ∧
        ∀ mate : ℕ → ℕ, ((range (3 * v)).map mate).Perm (range (3 * v)) →
        ∃ ps qs len, Adjusted (3 * v) (4 * R + D) s t M a b j y len ∧
          Joined (3 * v) k N n₁ n₂ (4 * R + D) B old₁ old₂ mate ps qs len

theorem assembly_of_intervals (h : IntervalPrinciple) : Assembly := by
  obtain ⟨K,V,L,hk,grow⟩ := packet_growth h
  obtain ⟨R₀,N₀,perm⟩ := permutations_of_intervals h
  refine ⟨K,V + N₀,L + R₀,hk,?_⟩
  intro v hv odd k N n₁ n₂ s t H M R D B a b y old₁ old₂ hp h₁ h₂ size ho hi hH hM
    small enough hd hb large pos bound balance ends
  have hk' : 0 < k := by omega
  have he : (3 * v - 1) / 2 = k - 1 := by omega
  obtain ⟨j,d,plan⟩ := distribute hH large pos bound balance
  refine ⟨j,d,plan,?_⟩
  intro mate hpairs
  obtain ⟨ps,len,outer,adj⟩ := grow v (by omega) odd plan hM small enough (D := D)
    (by omega) ends mate hpairs
  obtain ⟨qs,inner⟩ := perm v (by omega) odd B (by omega) _ (inner_perm hk' hp)
  rw [he] at outer inner
  exact ⟨ps,qs,len,adj,joined_of_acts hk' hp h₁ h₂ size ho hi outer inner⟩

#print axioms assembly_of_intervals

end Cut.Join
