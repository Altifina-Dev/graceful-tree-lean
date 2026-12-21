import Cut.JoinWindowSites

/-!
Each run starts at an old vertex, traverses n new vertices and
optionally returns to another old vertex. Number vertices from zero.
For an edge from t−1 to t, one of the two new endpoints is responsible
for inserting the edge. For a run with just one new endpoint at this
edge, that endpoint is responsible.
-/

namespace Cut.Join.Grid

open Finset

structure Run where
  n : ℕ
  a : ℕ
  b : ℕ
  joined : Bool

namespace Run

variable {ι : Type*} {A : Finset ι} {f : ι → Run} {i : ι} {t K : ℕ}

def inside (w : Run) (t : ℕ) := 1 ≤ t ∧ t ≤ w.n
def edge (w : Run) (t : ℕ) := 1 ≤ t ∧ t ≤ w.n + w.joined.toNat

def old (f : ι → Run) (x : ι × ℕ) := if x.2 = 0 then (f x.1).a else (f x.1).b

def jobs (A : Finset ι) (f : ι → Run) :=
  A.disjiUnion (fun i => (Icc 1 (f i).n).map (Function.Embedding.sectR i ℕ))
    (by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨_,_,rfl⟩ := mem_map.mp hx
      obtain ⟨_,_,e⟩ := mem_map.mp hy
      exact ne (congrArg Prod.fst e.symm))

theorem mem_jobs {x : ι × ℕ} : x ∈ jobs A f ↔ x.1 ∈ A ∧ (f x.1).inside x.2 := by
  rcases x with ⟨i,t⟩
  simp [jobs,inside,Function.Embedding.sectR]

theorem jobs_start : (i,0) ∉ jobs A f := by simp [mem_jobs,inside]

theorem jobs_end : (i,(f i).n+1) ∉ jobs A f := by simp [mem_jobs,inside]

def band (w : Run) (K t : ℕ) :=
  if w.joined then min t (w.n+1-t) else t*K

def stage (w : Run) (K t : ℕ) :=
  2*w.band K t + (if w.n+1 < 2*t then 1 else 0)

def prev (f : ι → Run) (x : ι × ℕ) :=
  (if (f x.1).joined = false ∨ 2*x.2 ≤ (f x.1).n+2 then [(x.1,x.2-1)] else []) ++
  (if (f x.1).joined = true ∧ (f x.1).n+1 ≤ 2*x.2 then [(x.1,x.2+1)] else [])

theorem mem_prev {x y : ι × ℕ} : y ∈ prev f x ↔
    (y = (x.1,x.2-1) ∧ ((f x.1).joined = false ∨ 2*x.2 ≤ (f x.1).n+2)) ∨
    (y = (x.1,x.2+1) ∧ (f x.1).joined = true ∧ (f x.1).n+1 ≤ 2*x.2) := by
  unfold prev
  split_ifs <;> simp_all

theorem prev_size (f : ι → Run) (x : ι × ℕ) : (prev f x).length ≤ 2 := by
  unfold prev
  split_ifs <;> simp

theorem stage_le {a b : Run} {t u : ℕ} (h : a.stage K t ≤ b.stage K u) :
    a.band K t ≤ b.band K u := by
  unfold stage at h
  split_ifs at h <;> omega

theorem step {x y : ι × ℕ} (hk : 0 < K) (hx : x ∈ jobs A f) (hy : y ∈ prev f x)
    (hm : y ∈ jobs A f) :
    (f y.1).stage K y.2 < (f x.1).stage K x.2 ∧
    (f x.1).band K x.2 ≤ (f y.1).band K y.2 + K := by
  obtain ⟨_,hl,hu⟩ := mem_jobs.mp hx
  obtain ⟨_,h₁,h₂⟩ := mem_jobs.mp hm
  rcases mem_prev.mp hy with ⟨rfl,h⟩ | ⟨rfl,h,h'⟩
  · cases e : (f x.1).joined with
    | false =>
      have hn : (x.2-1)*K + K = x.2*K := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hl]
      simp only [stage,band,e,Bool.false_eq_true,if_false]
      split_ifs <;> omega
    | true =>
      simp only [stage,band,e,if_true,Bool.true_eq_false,false_or] at h ⊢
      split_ifs <;> omega
  · simp only [stage,band,h,if_true]
    split_ifs <;> omega

theorem starting {x y : ι × ℕ} (hk : 0 < K) (hx : x ∈ jobs A f)
    (hy : y ∈ prev f x) (hm : y ∉ jobs A f) :
    (f x.1).band K x.2 ≤ K ∧
    (y = (x.1,0) ∨ (f x.1).joined = true ∧ y = (x.1,(f x.1).n+1)) := by
  obtain ⟨hi,hl,hu⟩ := mem_jobs.mp hx
  rcases mem_prev.mp hy with ⟨rfl,h⟩ | ⟨rfl,h,h'⟩
  · have eq : x.2 = 1 := by
      by_contra hn
      exact hm (mem_jobs.mpr ⟨hi,by dsimp [inside]; omega⟩)
    simp [band,eq]
    split <;> omega
  · have eq : x.2 = (f x.1).n := by
      by_contra hn
      exact hm (mem_jobs.mpr ⟨hi,by dsimp [inside]; omega⟩)
    simp [band,h,eq]
    omega

#print axioms step
#print axioms starting

theorem occupancy (hk : 0 < K) (j : ℕ) :
    ((jobs A f).filter (fun x => (f x.1).band K x.2 = j)).card ≤ 2*A.card := by
  let mark := fun x : ι × ℕ => (x.1,decide ((f x.1).n+1 < 2*x.2))
  have size : (A ×ˢ (univ : Finset Bool)).card = 2*A.card := by
    rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  rw [← size]
  apply card_le_card_of_injOn mark
  · intro x hx
    exact mem_product.mpr ⟨(mem_jobs.mp (mem_filter.mp hx).1).1,mem_univ _⟩
  · rintro ⟨i,t⟩ hx ⟨l,u⟩ hy e
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have eq : i = l := congrArg Prod.fst e
    subst l
    obtain ⟨_,_,h₃⟩ := mem_jobs.mp hx
    obtain ⟨_,_,h₄⟩ := mem_jobs.mp hy
    change t ≤ (f i).n at h₃
    change u ≤ (f i).n at h₄
    refine Prod.ext rfl ?_
    change t = u
    have ht : (f i).band K t = (f i).band K u := h₁.trans h₂.symm
    cases h : (f i).joined
    · simp [band,h] at ht
      omega
    · simp [band,h] at ht
      simp [mark] at e
      omega

theorem cover (hi : i ∈ A) (hn : 0 < (f i).n) (ht : (f i).edge t) :
    ∃ x ∈ jobs A f, ∃ y ∈ prev f x,
      (x = (i,t) ∧ y = (i,t-1)) ∨ (x = (i,t-1) ∧ y = (i,t)) := by
  obtain ⟨ht,hu⟩ := ht
  by_cases h : (f i).joined = false ∨ 2*t ≤ (f i).n+2
  · have le : t ≤ (f i).n := by
      rcases h with e | e
      · simp [e] at hu; exact hu
      · omega
    exact ⟨(i,t),mem_jobs.mpr ⟨hi,ht,le⟩,(i,t-1),mem_prev.mpr (Or.inl ⟨rfl,h⟩),Or.inl ⟨rfl,rfl⟩⟩
  · have hj : (f i).joined = true := by cases h' : (f i).joined <;> simp_all
    simp [hj] at hu
    refine ⟨(i,t-1),mem_jobs.mpr ⟨hi,by dsimp [inside]; omega⟩,(i,t),?_,Or.inr ⟨rfl,rfl⟩⟩
    exact mem_prev.mpr (Or.inr ⟨by rw [show (i,t-1).2+1 = t from Nat.sub_add_cancel ht],hj,
      by dsimp; omega⟩)

#print axioms occupancy
#print axioms cover

end Run

end Cut.Join.Grid
