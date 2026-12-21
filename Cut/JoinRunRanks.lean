import Cut.JoinRuns

/-!
Translate site placement into sequences of ranks on paths. This
translation is independent of which endpoint inserts each edge.
-/

namespace Cut.Join.Grid.Run

open Finset

variable {ι : Type*} {A : Finset ι} {f : ι → Run} {i : ι} {t g K T R : ℕ}
    {used : Bool → List ℕ} {r : ι × ℕ → ℕ} {p : Sites (ι × ℕ)}

def edges (A : Finset ι) (f : ι → Run) (e : ι × ℕ) := e.1 ∈ A ∧ (f e.1).edge e.2

def sumRank (r : ι × ℕ → ℕ) (e : ι × ℕ) := r (e.1,e.2-1) + r e

structure Positioned (A : Finset ι) (f : ι → Run) (used : Bool → List ℕ)
    (g : ℕ) (r : ι × ℕ → ℕ) : Prop where
  start : ∀ i ∈ A, r (i,0) = (f i).a
  finish : ∀ i ∈ A, (f i).joined = true → r (i,(f i).n+1) = (f i).b
  clear : ∀ x ∈ jobs A f, ∀ z ∈ used false, separated g (r x) z
  distinct : ∀ x ∈ jobs A f, ∀ y ∈ jobs A f, x ≠ y → separated g (r x) (r y)
  fresh : ∀ e, edges A f e → ∀ z ∈ used true, separated g (sumRank r e) z
  sums : ∀ e, edges A f e → ∀ d, edges A f d → e ≠ d → separated g (sumRank r e) (sumRank r d)

def Covers (A : Finset ι) (f : ι → Run) (p : Sites (ι × ℕ)) :=
  ∀ i ∈ A, ∀ t, (f i).edge t → ∃ x ∈ p.work, ∃ y ∈ p.prev x,
    (x = (i,t) ∧ y = (i,t-1)) ∨ (x = (i,t-1) ∧ y = (i,t))

theorem Covers.read (c : Covers A f p) {e : ι × ℕ} (he : edges A f e) (r : ι × ℕ → ℕ) :
    ∃ x ∈ p.work, ∃ y ∈ p.prev x, (x.1,max x.2 y.2) = e ∧
      Sites.value r x (some y) = sumRank r e := by
  rcases e with ⟨i,t⟩
  obtain ⟨x,hx,y,hy,eq⟩ := c i he.1 t he.2
  refine ⟨x,hx,y,hy,?_⟩
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Sites.value,sumRank,Nat.add_comm]

theorem positioned (h : Sites.Valid p p.work r) (hw : p.work = jobs A f)
    (hb : p.base = old f) (c : Covers A f p) : Positioned A f p.used p.g r := by
  constructor
  · intro i _
    rw [h.fixed _ (by rw [hw]; exact jobs_start),hb]
    rfl
  · intro i _ _
    rw [h.fixed _ (by rw [hw]; exact jobs_end),hb]
    simp [old]
  · rw [← hw]
    intro x hx z hz
    exact h.clean x hx none Sites.mem_none z hz
  · rw [← hw]
    intro x hx y hy hn
    exact h.distinct x hx none Sites.mem_none y hy none Sites.mem_none rfl (Or.inl hn)
  · intro e he z hz
    obtain ⟨x,hx,y,hy,_,eq⟩ := c.read he r
    rw [← eq]
    exact h.clean x hx _ (Sites.mem_some.mpr hy) z hz
  · intro e he d hd ne
    obtain ⟨x,hx,y,hy,h₁,eq⟩ := c.read he r
    obtain ⟨u,hu,v,hv,h₂,eq'⟩ := c.read hd r
    rw [← eq,← eq']
    refine h.distinct x hx _ (Sites.mem_some.mpr hy) u hu _ (Sites.mem_some.mpr hv) rfl ?_
    by_cases h : x = u
    · right
      intro h'
      exact ne (h₁.symm.trans (by rwa [h,Option.some.inj h']))
    · exact Or.inl h

structure Starts (A : Finset ι) (f : ι → Run) (used : Bool → List ℕ) (T R g : ℕ) : Prop where
  positive : ∀ i ∈ A, 0 < (f i).n
  first : ∀ i ∈ A, (f i).a ∈ used false ∧ (f i).a < T+R
  last : ∀ i ∈ A, (f i).joined = true → (f i).b ∈ used false ∧ (f i).b < T+R
  separate : ∀ i ∈ A, (f i).joined = true → (f i).n = 1 → separated g (f i).a (f i).b

def index (f : ι → Run) (K : ℕ) (x : ι × ℕ) := (f x.1).band K x.2

def sites (A : Finset ι) (f : ι → Run) (used : Bool → List ℕ) (T R K g : ℕ) :
    Sites (ι × ℕ) :=
  ⟨jobs A f,fun x => (f x.1).stage K x.2,prev f,old f,used,
   fun x => T+index f K x*R,fun x => T+(index f K x+1)*R,g⟩

namespace Starts

variable (s : Starts A f used T R g)
include s

theorem at_start (hk : 0 < K) {x y : ι × ℕ} (hx : x ∈ jobs A f)
    (hy : y ∈ prev f x) (hm : y ∉ jobs A f) :
    index f K x ≤ K ∧ old f y ∈ used false ∧ old f y < T+R := by
  obtain ⟨le,h⟩ := starting hk hx hy hm
  refine ⟨le,?_⟩
  have hi := (mem_jobs.mp hx).1
  rcases h with rfl | ⟨hj,rfl⟩
  · exact s.first _ hi
  · simpa [old] using s.last _ hi hj

theorem distinct {x y z : ι × ℕ} (hx : x ∈ jobs A f)
    (hy : y ∈ prev f x) (hz : z ∈ prev f x)
    (h₁ : y ∉ jobs A f) (h₂ : z ∉ jobs A f) (ne : y ≠ z) :
    separated g (old f y) (old f z) := by
  have aux {a b} (ha : a ∈ prev f x) (hb : b ∈ prev f x)
      (eq : a = (x.1,0)) (hj : (f x.1).joined = true) (eq' : b = (x.1,(f x.1).n+1)) :
      separated g (old f a) (old f b) := by
    subst a b
    obtain ⟨hi,hl,hu⟩ := mem_jobs.mp hx
    have le : (f x.1).n = 1 := by
      simp only [mem_prev,Prod.mk.injEq,true_and] at ha hb
      omega
    simpa [old] using s.separate _ hi hj le
  rcases (starting (K := 1) (by decide) hx hy h₁).2 with e | ⟨a,e⟩ <;>
    rcases (starting (K := 1) (by decide) hx hz h₂).2 with e' | ⟨b,e'⟩
  · exact (ne (e.trans e'.symm)).elim
  · exact aux hy hz e b e'
  · exact (aux hz hy e' a e).symm
  · exact (ne (e.trans e'.symm)).elim

#print axioms distinct

theorem rows (hk : 0 < K) (hg : g ≤ R)
    (room : 2*g*(3*((used false).length+(used true).length+3*((K+3)*(2*A.card)))) < R) :
    Sites.Rows (sites A f used T R K g) (index f K) T R K (2*A.card) := by
  constructor
  · constructor
    · exact fun x _ => prev_size _ x
    · exact fun _ hx _ hy hm => (step hk hx hy hm).1
    · exact fun _ hx _ hy hm => (s.at_start hk hx hy hm).2.1
    · exact fun _ hx _ hy _ hz h₁ h₂ ne => s.distinct hx hy hz h₁ h₂ ne
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ le => stage_le le
  · exact fun _ hx _ hy hm => (step hk hx hy hm).2
  · exact fun _ hx _ hy hm => ⟨(s.at_start hk hx hy hm).1,(s.at_start hk hx hy hm).2.2⟩
  · exact fun j => occupancy hk j
  · exact room
  · exact hg

theorem assign (hk : 0 < K) (hg : g ≤ R)
    (room : 2*g*(3*((used false).length+(used true).length+3*((K+3)*(2*A.card)))) < R) :
    ∃ r, Positioned A f used g r ∧
      ∀ x ∈ jobs A f, T+index f K x*R ≤ r x ∧ r x < T+(index f K x+1)*R := by
  obtain ⟨r,h⟩ := (s.rows hk hg room).assign
  have c : Covers A f (sites A f used T R K g) :=
    fun i hi _ ht => cover hi (s.positive i hi) ht
  exact ⟨r,positioned h rfl rfl c,h.window⟩

#print axioms assign

end Starts

#print axioms positioned

end Cut.Join.Grid.Run
